# rust-exception: independent zero-shared-code verifier for R(4,4,4;3) witnesses (stdlib + numpy)
"""Independent zero-shared-code verifier for R(4,4,4;3) witness files:
  n=<int>, gen=<comma-sep perm> (0 or more; empty => trivial group {id}), colors=<comma-sep 0/1/2>.
1. Checks every generator is a bijection on {0..n-1} and every color is in {0,1,2}.
2. Reconstructs triple orbits via BFS in lex-min discovery order (matching the witness schema)
   and verifies every C(n,3) triple x generator satisfies strict G-invariance.
3. Exhaustively checks ALL C(n,4) 4-subsets with zero pruning (enforcing checked == comb(n,4)
   via explicit RuntimeError, immune to `python -O`).
4. Runs 7 deterministic negative controls + 1 positive control under --self-test.
"""
import math
import sys
import time
import numpy as np


def parse_witness(path):
    n = None
    gens = []
    cols = None
    with open(path, encoding="utf-8") as f:
        for line in f:
            l = line.strip()
            if l.startswith("n="):
                n = int(l[2:])
            elif l.startswith("gen="):
                gens.append([int(x) for x in l[4:].split(",")])
            elif l.startswith("colors="):
                cols = [int(x) for x in l[7:].split(",")]
    assert n is not None and cols is not None, "incomplete witness file"
    return n, gens, cols


def verify_data(n, gens, cols):
    t0 = time.time()
    if n < 4:
        return False, f"n={n} too small"
    for gi, g in enumerate(gens):
        if len(g) != n or sorted(g) != list(range(n)):
            return False, f"gen[{gi}] is not a bijection on 0..{n-1}"
    if any(c not in (0, 1, 2) for c in cols):
        return False, "color outside {0,1,2}"

    # Reconstruct orbits independently via BFS in lex-min order (matching witness file schema)
    C = np.full((n, n, n), -1, dtype=np.int8)
    oid = 0
    for a in range(n):
        for b in range(a + 1, n):
            for c in range(b + 1, n):
                if C[a, b, c] != -1:
                    continue
                if oid >= len(cols):
                    return False, f"too few colors ({len(cols)}) at orbit {oid}"
                col = cols[oid]
                C[a, b, c] = col
                stack = [(a, b, c)]
                while stack:
                    u0, u1, u2 = stack.pop()
                    for g in gens:
                        v0, v1, v2 = sorted((g[u0], g[u1], g[u2]))
                        if C[v0, v1, v2] == -1:
                            C[v0, v1, v2] = col
                            stack.append((v0, v1, v2))
                        elif C[v0, v1, v2] != col:
                            return False, f"invariance conflict at {(v0, v1, v2)}"
                oid += 1
    if oid != len(cols):
        return False, f"color count mismatch: got {len(cols)}, expected {oid}"

    # Independent strict G-invariance check over ALL C(n,3) triples x ALL generators
    tri_checked = 0
    for g in gens:
        for a in range(n):
            ga = g[a]
            for b in range(a + 1, n):
                gb = g[b]
                row = C[a, b, b + 1 :]
                gcs = np.array([g[c] for c in range(b + 1, n)], dtype=np.int32)
                tri_checked += len(gcs)
                xs = np.minimum(np.minimum(ga, gb), gcs)
                zs = np.maximum(np.maximum(ga, gb), gcs)
                ys = ga + gb + gcs - xs - zs
                if not np.all(C[xs, ys, zs] == row):
                    return False, "strict G-invariance violated on triple!"
    if tri_checked != len(gens) * math.comb(n, 3):
        raise RuntimeError(f"tri_checked mismatch: {tri_checked} != {len(gens) * math.comb(n, 3)}")

    # Zero-pruning exhaustive check over ALL C(n,4) 4-subsets!
    checked = 0
    for a in range(n - 3):
        Ca = C[a]
        for b in range(a + 1, n - 2):
            row = Ca[b, b + 1 :]
            m = len(row)
            if m < 2:
                continue
            iu, ju = np.triu_indices(m, k=1)
            c1, c2 = row[iu], row[ju]
            same = (c1 == c2)
            if np.any(same):
                ci = iu[same] + b + 1
                di = ju[same] + b + 1
                col = c1[same]
                hit = (Ca[ci, di] == col) & (C[b, ci, di] == col)
                if np.any(hit):
                    k = int(np.argmax(hit))
                    return False, f"MONO K4^(3): ({a},{b},{int(ci[k])},{int(di[k])}) color={int(col[k])}"
            checked += m * (m - 1) // 2
    if checked != math.comb(n, 4):
        raise RuntimeError(f"checked4 mismatch: {checked} != {math.comb(n, 4)}")
    counts = [int(np.sum(C == k)) for k in range(3)]
    dt = time.time() - t0
    return True, (
        f"IND_EXACT_PASS n={n} R(4,4,4;3)>={n+1} orbits={oid} "
        f"tri_inv={tri_checked} checked4={checked} counts={counts} ({dt:.2f}s)"
    )


if __name__ == "__main__":
    if len(sys.argv) == 3 and sys.argv[1] == "--self-test":
        def expect_fail(tag, res, prefix):
            ok_r, msg_r = res
            print(f"{tag}: {ok_r} {msg_r}")
            if ok_r or not msg_r.startswith(prefix):
                raise RuntimeError(f"{tag} wrong path: ok={ok_r}, expected prefix {prefix!r}, got {msg_r!r}")

        n, gens, cols = parse_witness(sys.argv[2])
        ok, msg = verify_data(n, gens, cols)
        print("POS_CTRL:", ok, msg)
        if not ok:
            raise RuntimeError(f"POS_CTRL failed: {msg}")
        expect_fail("NEG_1 all_zero", verify_data(n, gens, [0] * len(cols)), "MONO K4^(3): (0,1,2,3)")
        # Deterministic NEG_2: map the 4 triples of {0,1,2,3} to orbit ids and force all 4 to color 0
        orb_of = {}
        oid = 0
        for a in range(n):
            for b in range(a + 1, n):
                for c in range(b + 1, n):
                    t = (a, b, c)
                    if t in orb_of:
                        continue
                    orb_of[t] = oid
                    stk = [t]
                    while stk:
                        u0, u1, u2 = stk.pop()
                        for g in gens:
                            v = tuple(sorted((g[u0], g[u1], g[u2])))
                            if v not in orb_of:
                                orb_of[v] = oid
                                stk.append(v)
                    oid += 1
        c2 = list(cols)
        for t in ((0, 1, 2), (0, 1, 3), (0, 2, 3), (1, 2, 3)):
            c2[orb_of[t]] = 0
        expect_fail("NEG_2 plant_0123", verify_data(n, gens, c2), "MONO K4^(3): (0,1,2,3)")
        g3 = [list(g) for g in gens] if gens else [list(range(n))]
        g3[0][0] = g3[0][1]
        expect_fail("NEG_3 bad_gen", verify_data(n, g3, cols), "gen[0] is not a bijection")
        g4 = [list(g) + [n] for g in gens]
        expect_fail("NEG_4 wrong_n_valid_gens", verify_data(n + 1, g4, cols), "too few colors")
        expect_fail("NEG_5 extra_color", verify_data(n, gens, cols + [0]), "color count mismatch")
        expect_fail("NEG_6 color_out_of_range", verify_data(n, gens, [3] + cols[1:]), "color outside {0,1,2}")
        # Deterministic NEG_7: n=5 where ONLY the very last 4-set (1,2,3,4) is monochromatic
        # Triples in lex order for n=5 (10 triples):
        # 0:(0,1,2)=1, 1:(0,1,3)=2, 2:(0,1,4)=1, 3:(0,2,3)=2, 4:(0,2,4)=1, 5:(0,3,4)=2,
        # 6:(1,2,3)=0, 7:(1,2,4)=0, 8:(1,3,4)=0, 9:(2,3,4)=0
        expect_fail("NEG_7 last_row_1234", verify_data(5, [], [1, 2, 1, 2, 1, 2, 0, 0, 0, 0]), "MONO K4^(3): (1,2,3,4)")
        print("ALL 7 NEGATIVE CONTROLS + 1 POSITIVE CONTROL PASSED (IMMUNE TO -O)!")
        sys.exit(0)
    if len(sys.argv) < 2:
        print("usage: verify_r4443_independent.py <witness.txt ...> | --self-test <pos.txt>")
        sys.exit(2)
    for p in sys.argv[1:]:
        n, gens, cols = parse_witness(p)
        ok, msg = verify_data(n, gens, cols)
        print(f"{p}: {'PASS' if ok else 'FAIL'}: {msg}")
        if not ok:
            sys.exit(1)
