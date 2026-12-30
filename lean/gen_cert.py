"""Witness files -> pure-kernel Lean certificates for R(4,4,4;3) >= n+1.

    python gen_cert.py [--shards K] [--build] WITNESS.txt [WITNESS2.txt ...]

Each witness (n=, gen=, colors= lines, orbits in lex-min discovery order) becomes
Ramsey/N<n>/{Data,Shard0..Shard<K-1>}.lean, and Solution.lean is rewritten with one theorem per
witness listed.  Ramsey/Sound.lean is generic and never touched.

Symmetry used by the certificate: a generator acting as v -> v+1 inside m consecutive blocks of
p points and fixing the rest.  Without such a generator p=1 (no symmetry) is used, so any
colouring works.  Nothing here is trusted: the Lean kernel re-checks the resulting colouring.
"""
import argparse
import hashlib
import os
import re
import shutil
import subprocess
import sys

ROOT = os.path.dirname(os.path.abspath(__file__))


def parse_witness(path):
    raw = open(path, "rb").read()
    n, gens, cols = None, [], None
    for line in raw.decode("utf-8").splitlines():
        name, _, val = line.strip().partition("=")
        if name == "n":
            n = int(val)
        elif name == "gen":
            gens.append([int(x) for x in val.split(",")])
        elif name == "colors":
            cols = [int(x) for x in val.split(",")]
    if n is None or cols is None:
        sys.exit(f"{path}: incomplete witness")
    if any(sorted(g) != list(range(n)) for g in gens) or not set(cols) <= {0, 1, 2}:
        sys.exit(f"{path}: malformed generator or colour")
    return n, gens, cols, hashlib.sha256(raw).hexdigest().upper()


def expand(n, gens, cols):
    """Colour of every sorted triple, orbit by orbit in the witness order."""
    color, oid = {}, 0
    for a in range(n):
        for b in range(a + 1, n):
            for c in range(b + 1, n):
                if (a, b, c) in color:
                    continue
                if oid >= len(cols):
                    sys.exit("too few colours for the orbits of the generators")
                k = color[a, b, c] = cols[oid]
                oid += 1
                stack = [(a, b, c)]
                while stack:
                    t = stack.pop()
                    for g in gens:
                        u = tuple(sorted((g[t[0]], g[t[1]], g[t[2]])))
                        if u not in color:
                            color[u] = k
                            stack.append(u)
    if oid != len(cols):
        sys.exit(f"{len(cols)} colours given, {oid} orbits found")
    return color


def block_shift(n, gens):
    """(p, m) for the block-cyclic generator with the fewest representatives; (1, n) if none."""
    best = (1, n)
    for g in gens:
        p = next((v + 1 for v in range(n) if g[v] != v + 1), 1)
        if p < 2:
            continue
        m = 0
        while (m + 1) * p <= n and all(
            g[m * p + r] == m * p + (r + 1) % p for r in range(p)
        ):
            m += 1
        if all(g[v] == v for v in range(m * p, n)) and m + n - m * p < best[1] + n - best[0] * best[1]:
            best = (p, m)
    return best


def tables(n, p, m, color):
    """T0, T1: bit y*n+z of entry i is set iff {rep_i, y, z} has colour 0 / 1 (y != z > rep_i)."""
    q = p * m

    def sh(v):
        return v // p * p + (v + 1) % p if v < q else v

    for t, k in color.items():
        if color[tuple(sorted(map(sh, t)))] != k:
            sys.exit(f"witness is not invariant under the block shift at {t}")
    reps = [*range(0, q, p), *range(q, n)]
    out = [[0] * len(reps), [0] * len(reps)]
    for i, a in enumerate(reps):
        for y in range(a + 1, n):
            for z in range(y + 1, n):
                k = color[a, y, z]
                if k < 2:
                    out[k][i] |= 1 << (y * n + z) | 1 << (z * n + y)
    return out


def segments(n, p, m, shards):
    """Cut the jobs 0..n+m-1 of `Cert.chk` into contiguous parts of similar estimated cost."""
    reps = [*range(0, p * m, p), *range(p * m, n)]
    cost = [(n - b) * (25 * sum(a < b for a in reps) + 150) for b in range(n)]
    cost += [(n - i * p) * (140 * (p - 1) + 15 * p) for i in range(m)]
    total, acc, segs, cur = sum(cost), 0, [], []
    for j, c in enumerate(cost):
        cur.append(j)
        acc += c
        if acc * shards >= total * (len(segs) + 1) and len(segs) < shards - 1 and j < n + m - 1:
            segs.append(cur)
            cur = []
    return segs + [cur]


def write(path, text):
    os.makedirs(os.path.dirname(path), exist_ok=True)
    with open(path, "w", encoding="utf-8", newline="\n") as f:
        f.write(text)


def emit(path, shards):
    n, gens, cols, sha = parse_witness(path)
    p, m = block_shift(n, gens)
    t0, t1 = tables(n, p, m, expand(n, gens, cols))
    segs = segments(n, p, m, shards)
    ns = f"Ramsey.N{n}"
    out = os.path.join(ROOT, "Ramsey", f"N{n}")
    if os.path.isdir(out):
        for f in os.listdir(out):
            if re.fullmatch(r"(Data|Shard\d+)\.lean", f):
                os.remove(os.path.join(out, f))
    rows = [",\n    ".join(hex(x) for x in t) for t in (t0, t1)]
    write(os.path.join(out, "Data.lean"), f"""\
import Ramsey.Sound
/-! Generated by `gen_cert.py` from `{os.path.basename(path)}`
(SHA-256 {sha}).
`{m}` blocks of `Z_{p}` plus `{n - p * m}` fixed points. -/

namespace {ns}

def cert : Cert where
  p := {p}
  m := {m}
  n := {n}
  T0 := [
    {rows[0]}]
  T1 := [
    {rows[1]}]

end {ns}
""")
    for i, seg in enumerate(segs):
        write(os.path.join(out, f"Shard{i}.lean"), f"""\
import {ns}.Data

namespace {ns}

def seg{i} : List Nat := {seg}

theorem shard{i} : seg{i}.all cert.chk = true := by decide +kernel

end {ns}
""")
    print(f"n={n}: Z_{p} on {m} blocks + {n - p * m} fixed, {len(segs)} shards")
    return n, m, len(segs), os.path.basename(path), sha


def theorem(n, m, k, name, sha):
    ns = f"N{n}"
    segs, glue = f"{ns}.seg{k - 1}", f"{ns}.shard{k - 1}"
    for i in reversed(range(k - 1)):
        segs = f"{ns}.seg{i} ++ ({segs})"
        glue = f"list_all_append {ns}.shard{i} ({glue})"
    return f"""
/-- Finite check for `{name}` (SHA-256 {sha}). -/
theorem cert_{n} : (List.range {n + m}).all {ns}.cert.chk = true := by
  rw [show List.range {n + m} =
    {segs} from
    by decide +kernel]
  exact {glue}

/-- `R(4,4,4;3) ≥ {n + 1}`: a 3-colouring of the triples of {n} points without monochromatic `K_4`. -/
theorem R4_4_4_3_ge_{n + 1} :
    ∃ color3 : Fin {n} → Fin {n} → Fin {n} → Fin 3,
      (∀ a b c, color3 b a c = color3 a b c) ∧
      (∀ a b c, color3 a c b = color3 a b c) ∧
      (∀ v0 v1 v2 v3 : Fin {n},
        v0 ≠ v1 → v0 ≠ v2 → v0 ≠ v3 →
        v1 ≠ v2 → v1 ≠ v3 → v2 ≠ v3 →
        ¬ (color3 v0 v1 v2 = color3 v0 v1 v3 ∧
           color3 v0 v1 v2 = color3 v0 v2 v3 ∧
           color3 v0 v1 v2 = color3 v1 v2 v3)) :=
  Ramsey.main {ns}.cert rfl (by decide) (by decide +kernel) (by decide +kernel) cert_{n}
"""


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawTextHelpFormatter)
    ap.add_argument("witness", nargs="+")
    ap.add_argument("--shards", type=int, default=6)
    ap.add_argument("--build", action="store_true", help="run `lake build` afterwards")
    a = ap.parse_args()
    certs = sorted(emit(w, a.shards) for w in a.witness)
    if len({c[0] for c in certs}) != len(certs):
        sys.exit("two witnesses with the same n")
    imports = "".join(f"import Ramsey.N{c[0]}.Shard{i}\n" for c in certs for i in range(c[2]))
    checks = "".join(f"\n#print axioms R4_4_4_3_ge_{c[0] + 1}" for c in certs)
    write(os.path.join(ROOT, "Solution.lean"),
          "import Ramsey.Sound\n" + imports + "\nopen Ramsey\n" + "".join(theorem(*c) for c in certs) + checks + "\n")
    if a.build:
        lake = shutil.which("lake") or os.path.expanduser("~/.elan/bin/lake.exe")
        sys.exit(subprocess.call([lake, "build"], cwd=ROOT))


if __name__ == "__main__":
    main()
