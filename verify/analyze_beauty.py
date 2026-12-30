# rust-exception: user (3-uniform Ramsey witness structural invariant & mathematical-beauty analyzer)
"""Computes mathematically inspectable invariants of verified R(4,4,4;3) witnesses:
  1. Exact 4-subset color signature census: (4,0,0), (3,1,0) [tight guards], (2,2,0), (2,1,1)
     compared against uniform random baseline (1/27, 24/81, 18/81, 36/81).
  2. Exact 3-color link-graph statistics per vertex (apex vs group-orbit vertices).
  3. Exact 3x3 parent->child co-adaptation transition matrix M[old_c, new_c] along the staircase.
  4. Outputs JSON + Markdown report (zero absolute personal paths).
"""
import json
import math
import sys
import time
from pathlib import Path
import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parent))
from verify_r4443_independent import parse_witness


def reconstruct_tensor(n, gens, cols):
    C = np.full((n, n, n), -1, dtype=np.int8)
    oid = 0
    for a in range(n):
        for b in range(a + 1, n):
            for c in range(b + 1, n):
                if C[a, b, c] != -1:
                    continue
                col = cols[oid]
                C[a, b, c] = col
                stk = [(a, b, c)]
                while stk:
                    u0, u1, u2 = stk.pop()
                    for g in gens:
                        v0, v1, v2 = sorted((g[u0], g[u1], g[u2]))
                        if C[v0, v1, v2] == -1:
                            C[v0, v1, v2] = col
                            stk.append((v0, v1, v2))
                oid += 1
    assert oid == len(cols)
    return C


def signature_census_and_links(n, C):
    # Count exact 4-subset color signatures over ALL C(n,4) 4-subsets:
    # Each 4-set has 4 triple colors c0, c1, c2, c3 in {0,1,2}.
    # Map sorted multiplicity pattern:
    #   (4,0,0): all 4 equal -> MUST BE 0
    #   (3,1,0): 3 equal + 1 different (tight boundary / guard 4-sets)
    #   (2,2,0): 2 of one color + 2 of another
    #   (2,1,1): all 3 colors present (rainbow-saturated)
    sig_400 = 0
    sig_310 = 0
    sig_220 = 0
    sig_211 = 0
    checked = 0
    for a in range(n - 3):
        Ca = C[a]
        for b in range(a + 1, n - 2):
            row = Ca[b, b + 1 :]
            m = len(row)
            if m < 2:
                continue
            iu, ju = np.triu_indices(m, k=1)
            c0 = row[iu]          # (a,b,c)
            c1 = row[ju]          # (a,b,d)
            ci = iu + b + 1
            di = ju + b + 1
            c2 = Ca[ci, di]       # (a,c,d)
            c3 = C[b, ci, di]     # (b,c,d)
            # Count occurrences of colors 0, 1, 2 per 4-set
            k0 = (c0 == 0).astype(np.int8) + (c1 == 0) + (c2 == 0) + (c3 == 0)
            k1 = (c0 == 1).astype(np.int8) + (c1 == 1) + (c2 == 1) + (c3 == 1)
            k2 = 4 - k0 - k1
            mx = np.maximum(np.maximum(k0, k1), k2)
            mn = np.minimum(np.minimum(k0, k1), k2)
            sig_400 += int(np.sum(mx == 4))
            sig_310 += int(np.sum(mx == 3))
            sig_220 += int(np.sum((mx == 2) & (mn == 0)))
            sig_211 += int(np.sum((mx == 2) & (mn == 1)))
            checked += len(iu)
    assert checked == math.comb(n, 4)
    assert sig_400 + sig_310 + sig_220 + sig_211 == checked

    # Symmetric 3-tensor lookup for link-graph degree profiles
    # Count per-vertex triple counts by color
    v_deg = np.zeros((n, 3), dtype=np.int64)
    tri_tot = np.zeros(3, dtype=np.int64)
    for a in range(n):
        for b in range(a + 1, n):
            row = C[a, b, b + 1 :]
            for col in (0, 1, 2):
                mask = (row == col)
                cnt = int(np.sum(mask))
                tri_tot[col] += cnt
                v_deg[a, col] += cnt
                v_deg[b, col] += cnt
                v_deg[b + 1 :, col] += mask
    assert int(np.sum(tri_tot)) == math.comb(n, 3)

    # Link-graph edge shares per vertex (total incident triples = C(n-1, 2))
    inc = math.comb(n - 1, 2)
    deg_frac = v_deg / float(inc)
    return {
        "n": n,
        "lower_bound": n + 1,
        "total_triples": int(math.comb(n, 3)),
        "total_4sets": int(checked),
        "color_counts": [int(x) for x in tri_tot],
        "color_shares_pct": [round(100.0 * int(x) / math.comb(n, 3), 4) for x in tri_tot],
        "signatures": {
            "4_0_0_mono": sig_400,
            "3_1_0_guard": sig_310,
            "2_2_0_split": sig_220,
            "2_1_1_rainbow": sig_211,
        },
        "signature_pct": {
            "4_0_0_mono": round(100.0 * sig_400 / checked, 5),
            "3_1_0_guard": round(100.0 * sig_310 / checked, 4),
            "2_2_0_split": round(100.0 * sig_220 / checked, 4),
            "2_1_1_rainbow": round(100.0 * sig_211 / checked, 4),
        },
        "random_baseline_pct": {
            "4_0_0_mono": round(100.0 / 27.0, 4),
            "3_1_0_guard": round(100.0 * 24.0 / 81.0, 4),
            "2_2_0_split": round(100.0 * 18.0 / 81.0, 4),
            "2_1_1_rainbow": round(100.0 * 36.0 / 81.0, 4),
        },
        "vertex_color_share_range_pct": [
            [round(100.0 * float(np.min(deg_frac[:, c])), 2), round(100.0 * float(np.max(deg_frac[:, c])), 2)]
            for c in range(3)
        ],
    }


def coadaptation_matrix(n_par, C_par, C_ch):
    M = np.zeros((3, 3), dtype=np.int64)
    for a in range(n_par):
        for b in range(a + 1, n_par):
            p = C_par[a, b, b + 1 : n_par]
            q = C_ch[a, b, b + 1 : n_par]
            for i in range(3):
                pi = (p == i)
                for j in range(3):
                    M[i, j] += int(np.sum(pi & (q == j)))
    tot = int(np.sum(M))
    pres = int(M[0, 0] + M[1, 1] + M[2, 2])
    return {
        "parent_n": n_par,
        "parent_triples": tot,
        "preserved": pres,
        "preserved_pct": round(100.0 * pres / tot, 4),
        "flipped": tot - pres,
        "flipped_pct": round(100.0 * (tot - pres) / tot, 4),
        "transition_matrix_3x3": M.tolist(),
    }


def main():
    import sys
    repo_root = Path(__file__).resolve().parent.parent
    witness_dir = Path(sys.argv[1]) if len(sys.argv) > 1 else (repo_root / "witnesses" / "r4443")
    chain = []
    for wf in sorted(witness_dir.glob("R4443_n*.txt"), key=lambda p: int(p.name.split("_")[1][1:])):
        ntag = wf.name.split("_")[1]
        num = int(ntag[1:])
        chain.append((f"{ntag} ({wf.name})", wf))
    report = []
    prev = None
    t0 = time.time()
    for label, path in chain:
        if not path.exists():
            continue
        n, gens, cols = parse_witness(path)
        C = reconstruct_tensor(n, gens, cols)
        st = signature_census_and_links(n, C)
        st["label"] = label
        st["orbits"] = len(cols)
        st["num_gens"] = len(gens)
        if prev is not None:
            st["coadapt_from_prev"] = coadaptation_matrix(prev[0], prev[1], C)
        report.append(st)
        prev = (n, C)
        print(
            f"{label:44s} | (4,0,0)={st['signatures']['4_0_0_mono']} "
            f"(3,1,0)={st['signature_pct']['3_1_0_guard']:.2f}% "
            f"(2,2,0)={st['signature_pct']['2_2_0_split']:.2f}% "
            f"(2,1,1)={st['signature_pct']['2_1_1_rainbow']:.2f}% "
            + (f"| pres={st['coadapt_from_prev']['preserved_pct']:.2f}%" if "coadapt_from_prev" in st else "")
        )
    out_json = witness_dir / "STRUCTURE_REPORT.json"
    out_json.write_text(json.dumps(report, indent=2), encoding="utf-8")
    print(f"Saved {out_json} in {time.time() - t0:.2f}s")


if __name__ == "__main__":
    main()
