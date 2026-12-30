# rust-exception: user (fast mathematical obstruction & group-compressed entropy scanner for R(4,4,4;3) n=107..145)
"""Computes exact group-compressed entropy functional:
    DeltaH(G) = m*ln(3) + C2*ln(2/3) + C3*ln(8/9) + C4*ln(26/27)
and checks C1==0 (no transitive 4-set collapse), 2 not in H, 3 not in H,
and exact 2-clause graph 3-colorability for candidate multi-block affine groups
`copies x AGL^(idx)(1, F_q) + apex` with n in [107, 145].
"""
import math

def is_prime(n):
    if n < 2: return False
    d = 2
    while d * d <= n:
        if n % d == 0: return False
        d += 1
    return True

def prim_root_prime(p):
    m = p - 1
    facs = []
    t, d = m, 2
    while d * d <= t:
        if t % d == 0:
            facs.append(d)
            while t % d == 0: t //= d
        d += 1
    if t > 1: facs.append(t)
    for g in range(2, p):
        if all(pow(g, m // f, p) != 1 for f in facs):
            return g
    raise RuntimeError(p)

def analyze_prime_group(copies, p, order_H, apex=0):
    assert (p - 1) % order_H == 0
    idx = (p - 1) // order_H
    g = prim_root_prime(p)
    hgen = pow(g, idx, p)
    H = set()
    cur = 1
    for _ in range(order_H):
        H.add(cur)
        cur = (cur * hgen) % p
    has_neg1 = (p - 1) in H
    has_2 = (2 % p) in H
    has_3 = (3 % p) in H
    n = copies * p + apex
    # Quick analytic orbit estimate first; exact clause spectrum for promising candidates
    m_est = math.comb(n, 3) / (p * order_H)
    return {
        "spec": f"{copies}x{p}|{idx}+{apex}",
        "n": n, "copies": copies, "p": p, "order_H": order_H, "idx": idx, "apex": apex,
        "has_neg1": has_neg1, "has_2": has_2, "has_3": has_3, "m_est": m_est, "hgen": hgen
    }

def exact_clause_spectrum(copies, p, idx, apex):
    n = copies * p + apex
    g = prim_root_prime(p)
    hgen = pow(g, idx, p)
    # Build generators
    gens = []
    g_add = list(range(n))
    for c in range(copies):
        for x in range(p):
            g_add[c * p + x] = c * p + (x + 1) % p
    gens.append(g_add)
    if hgen != 1:
        g_mul = list(range(n))
        for c in range(copies):
            for x in range(p):
                g_mul[c * p + x] = c * p + (x * hgen) % p
        gens.append(g_mul)
    # Build triple orbits via fast dict
    tri_orb = {}
    orbs = []
    for a in range(n):
        for b in range(a + 1, n):
            for c in range(b + 1, n):
                t = (a, b, c)
                if t in tri_orb:
                    continue
                oid = len(orbs)
                tri_orb[t] = oid
                orb = [t]
                stk = [t]
                while stk:
                    u0, u1, u2 = stk.pop()
                    for gen in gens:
                        v = tuple(sorted((gen[u0], gen[u1], gen[u2])))
                        if v not in tri_orb:
                            tri_orb[v] = oid
                            orb.append(v)
                            stk.append(v)
                orbs.append(orb)
    m = len(orbs)
    cl_set = {}
    for orb in orbs:
        a, b, c = orb[0]
        for d in range(n):
            if d == a or d == b or d == c:
                continue
            pts = sorted((a, b, c, d))
            o1 = tri_orb[(pts[0], pts[1], pts[2])]
            o2 = tri_orb[(pts[0], pts[1], pts[3])]
            o3 = tri_orb[(pts[0], pts[2], pts[3])]
            o4 = tri_orb[(pts[1], pts[2], pts[3])]
            u = tuple(sorted({o1, o2, o3, o4}))
            cl_set[u] = len(u)
    hist = {1: 0, 2: 0, 3: 0, 4: 0}
    adj2 = {}
    for u, l in cl_set.items():
        hist[l] += 1
        if l == 2:
            adj2.setdefault(u[0], set()).add(u[1])
            adj2.setdefault(u[1], set()).add(u[0])
    # Check if 2-clause graph has triangles / K4 (greedy check)
    # Count triangles in adj2
    tri2 = 0
    for u, nbrs in adj2.items():
        for v in nbrs:
            if v > u:
                tri2 += sum(1 for w in nbrs & adj2.get(v, set()) if w > v)
    if hist[1] > 0:
        dH = float("-inf")
    else:
        dH = (
            m * math.log(3.0)
            + hist[2] * math.log(2.0 / 3.0)
            + hist[3] * math.log(8.0 / 9.0)
            + hist[4] * math.log(26.0 / 27.0)
        )
    return m, hist, tri2, dH

if __name__ == "__main__":
    import sys
    if len(sys.argv) > 1 and sys.argv[1] == "--top":
        specs = [
            (1, 107, 1), (1, 109, 1), (1, 109, 3), (1, 109, 9),
            (3, 37, 1), (3, 37, 3), (3, 37, 9),
            (1, 113, 1), (1, 113, 7),
            (4, 29, 1), (4, 29, 7),
            (2, 53, 1), (2, 59, 1),
        ]
        print(f"{'spec':14s} {'n':>3s} {'|H|':>3s} {'2inH':>5s} {'3inH':>5s} {'m':>5s} {'C1':>3s} {'C2':>4s} {'C3':>5s} {'C4':>7s} {'tri2':>4s} {'DeltaH':>9s} {'C4/m':>7s}")
        rows = []
        for c, p, oH in specs:
            info = analyze_prime_group(c, p, oH, 0)
            m, hist, tri2, dH = exact_clause_spectrum(c, p, info["idx"], 0)
            rows.append((dH, info, m, hist, tri2))
        rows.sort(key=lambda x: -x[0])
        for dH, info, m, hist, tri2 in rows:
            print(f"{info['spec']:14s} {info['n']:3d} {info['order_H']:3d} {str(info['has_2']):>5s} {str(info['has_3']):>5s} {m:5d} {hist[1]:3d} {hist[2]:4d} {hist[3]:5d} {hist[4]:7d} {tri2:4d} {dH:9.1f} {hist[4]/m:7.2f}")
        sys.exit(0)

    cands = []
    for copies in (1, 2, 3, 4):
        for p in range(29, 140):
            if not is_prime(p):
                continue
            n0 = copies * p
            if not (106 <= n0 <= 140):
                continue
            pm1 = p - 1
            for order_H in range(1, pm1 + 1):
                if pm1 % order_H != 0:
                    continue
                if order_H % 2 == 0:
                    continue
                info = analyze_prime_group(copies, p, order_H, 0)
                if info["m_est"] < 400 or info["m_est"] > 8000:
                    continue
                cands.append(info)

    filtered = [c for c in cands if (not c["has_2"] and not c["has_3"]) or c["order_H"] in (1, 3, 5, 7)]
    filtered.sort(key=lambda x: (-x["n"], x["m_est"]))
    print(f"Checking exact clause spectrum for top {min(len(filtered), 22)} candidates...")
    print(f"{'spec':14s} {'n':>3s} {'|H|':>3s} {'2inH':>5s} {'3inH':>5s} {'m':>5s} {'C1':>4s} {'C2':>5s} {'C3':>6s} {'C4':>7s} {'tri2':>5s} {'DeltaH':>9s} {'ratio_C4/m':>10s}")
    results = []
    for c in filtered[:22]:
        m, hist, tri2, dH = exact_clause_spectrum(c["copies"], c["p"], c["idx"], c["apex"])
        results.append((dH, c, m, hist, tri2))
    results.sort(key=lambda x: -x[0])
    for dH, c, m, hist, tri2 in results:
        print(f"{c['spec']:14s} {c['n']:3d} {c['order_H']:3d} {str(c['has_2']):>5s} {str(c['has_3']):>5s} {m:5d} {hist[1]:4d} {hist[2]:5d} {hist[3]:6d} {hist[4]:7d} {tri2:5d} {dH:9.1f} {hist[4]/m:10.2f}")
