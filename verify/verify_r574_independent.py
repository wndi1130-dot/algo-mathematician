#!/usr/bin/env python3
# rust-exception: user  (the work order asks for an independent Python verifier)
"""Clean-room verifier for R(5,7;4) orbit colourings. Standard library only.

usage: verify_r574_independent.py WITNESS.json
       verify_r574_independent.py --selftest PUBLISHED_Q857.json

Points are 0..q-1 and infinity = q. A 4-set a,b,c,d is coloured by
table[cross ratio]; for group "psl" the table also depends on whether
-det(a,c)det(b,c)det(a,b) is a square ("table") or not ("table_ns").

Checks: (1) the colour does not depend on the order of the four points;
(2) no 5-set has all 4-subsets colour 0; (3) no 7-set has all 4-subsets
colour 1. Both groups allowed here are transitive on 3-subsets, so (2) and (3)
only need the sets containing {infinity, 0, 1}; that search is exhaustive.
"""

import copy
import itertools
import json
import sys
import time


class Rejected(Exception):
    def __init__(self, code, detail):
        super().__init__(f"{code}: {detail}")
        self.code = code
        self.detail = detail


class Colouring:
    def __init__(self, data):
        q = data.get("q")
        group = data.get("group", "pgl")
        if not isinstance(q, int) or q < 11:
            raise Rejected("FORMAT", "q missing or too small")
        if any(q % d == 0 for d in range(2, int(q**0.5) + 1)):
            raise Rejected("NOT_PRIME", f"q={q}")
        if group not in ("pgl", "psl"):
            raise Rejected("FORMAT", f"unknown group {group!r}")
        # PSL(2,q) is transitive on 3-subsets only when -1 is a non-square.
        if group == "psl" and q % 4 != 3:
            raise Rejected("GROUP_NOT_3_HOMOGENEOUS", f"PSL(2,{q}) with q mod 4 = {q % 4}")
        self.q = q
        self.psl = group == "psl"
        self.inv = [0] + [pow(x, -1, q) for x in range(1, q)]
        self.square = [False] * q
        for x in range(1, q):
            self.square[x * x % q] = True
        self.table = self._read(data, "table")
        self.table_ns = self._read(data, "table_ns") if self.psl else self.table
        self.vec = [(x, 1) for x in range(q)] + [(1, 0)]

    def _read(self, data, key):
        text = data.get(key)
        if not isinstance(text, str) or len(text) != self.q or set(text) - {"0", "1"}:
            raise Rejected("FORMAT", f"{key} must be {self.q} characters of 0/1")
        return [int(ch) for ch in text]

    def colour(self, a, b, c, d):
        q = self.q
        (a0, a1), (b0, b1), (c0, c1), (d0, d1) = self.vec[a], self.vec[b], self.vec[c], self.vec[d]
        ac = a0 * c1 - a1 * c0
        bc = b0 * c1 - b1 * c0
        lam = ac * (b0 * d1 - b1 * d0) * self.inv[(a0 * d1 - a1 * d0) * bc % q] % q
        if self.psl and not self.square[-ac * bc * (a0 * b1 - a1 * b0) % q]:
            return self.table_ns[lam]
        return self.table[lam]

    def check_symmetry(self):
        q = self.q
        non_square = next(x for x in range(2, q) if not self.square[x])
        bases = [1, non_square] if self.psl else [1]
        for w in bases:
            for lam in range(2, q):
                points = (q, 0, w, w * lam % q)
                seen = {self.colour(*p) for p in itertools.permutations(points)}
                if len(seen) != 1:
                    raise Rejected("NOT_S4_INVARIANT", {"lambda": lam, "points": points})

    def is_monochromatic(self, points, wanted):
        return all(self.colour(*four) == wanted for four in itertools.combinations(points, 4))

    def find_monochromatic(self, size, wanted):
        """A `size`-set containing {inf,0,1} with every 4-subset `wanted`."""
        colour = self.colour
        base = [self.q, 0, 1]

        def extend(chosen, candidates):
            for i, p in enumerate(candidates):
                grown = chosen + [p]
                if len(grown) == size:
                    return grown
                # Each candidate already fits `chosen`; only 4-sets that
                # contain both p and r are still unchecked.
                pairs = list(itertools.combinations(chosen, 2))
                rest = []
                for r in candidates[i + 1 :]:
                    for x, y in pairs:
                        if colour(x, y, p, r) != wanted:
                            break
                    else:
                        rest.append(r)
                if len(grown) + len(rest) >= size:
                    found = extend(grown, rest)
                    if found:
                        return found
            return None

        start = [x for x in range(2, self.q) if colour(*base, x) == wanted]
        return extend(base, start)


def verify(data):
    c = Colouring(data)
    c.check_symmetry()
    found = c.find_monochromatic(5, 0)
    if found:
        raise Rejected("MONO_K5_COLOR0", found)
    found = c.find_monochromatic(7, 1)
    if found:
        raise Rejected("MONO_K7_COLOR1", found)
    return c


def recoloured(data, points, value):
    """Give every class occurring among the 4-subsets of `points` colour `value`,
    keeping the table order independent."""
    c = Colouring(data)
    table = list(c.table)
    for four in itertools.combinations(points, 4):
        for a, b, x, d in itertools.permutations(four):
            (a0, a1), (b0, b1), (c0, c1), (d0, d1) = c.vec[a], c.vec[b], c.vec[x], c.vec[d]
            num = (a0 * c1 - a1 * c0) * (b0 * d1 - b1 * d0)
            den = (a0 * d1 - a1 * d0) * (b0 * c1 - b1 * c0)
            table[num * c.inv[den % c.q] % c.q] = value
    out = copy.deepcopy(data)
    out["table"] = "".join(map(str, table))
    return out


def expect(data, code):
    try:
        verify(data)
    except Rejected as r:
        assert r.code == code, f"expected {code}, got {r}"
        return r
    raise AssertionError(f"expected {code}, but the colouring was accepted")


def selftest(path):
    with open(path, encoding="utf-8") as fh:
        good = json.load(fh)
    assert good["q"] == 857 and good.get("group", "pgl") == "pgl"
    t = time.time()
    verify(good)
    print(f"positive control q=857 accepted ({time.time() - t:.1f}s)")
    q = good["q"]

    bad = dict(good)
    flipped = "1" if good["table"][5] == "0" else "0"
    bad["table"] = good["table"][:5] + flipped + good["table"][6:]
    r = expect(bad, "NOT_S4_INVARIANT")
    orbit_of_5 = {5, pow(5, -1, q), (1 - 5) % q, pow(-4 % q, -1, q),
                  5 * pow(4, -1, q) % q, 4 * pow(5, -1, q) % q}
    assert r.detail["lambda"] in orbit_of_5, r.detail
    print(f"negative 1 (one table entry flipped): {r.code} lambda={r.detail['lambda']}")

    for number, points, value, code in (
        (2, [q, 0, 1, 5, 9], 0, "MONO_K5_COLOR0"),
        (3, [q, 0, 1, 5, 9, 33, 70], 1, "MONO_K7_COLOR1"),
    ):
        bad = recoloured(good, points, value)
        assert bad["table"] != good["table"], "planted set was already monochromatic"
        planted = Colouring(bad)
        assert planted.is_monochromatic(points, value)
        r = expect(bad, code)
        assert planted.is_monochromatic(r.detail, value)
        # The reported set cannot have been monochromatic before the planting.
        assert not Colouring(good).is_monochromatic(r.detail, value)
        print(f"negative {number} (planted {points}): {r.code} set={r.detail}")

    bad = dict(good)
    bad["group"] = "psl"
    bad["table_ns"] = good["table"]
    r = expect(bad, "GROUP_NOT_3_HOMOGENEOUS")
    print(f"negative 4 (q=857 declared as PSL): {r.code} {r.detail}")
    print("SELFTEST PASSED")


def main(argv):
    if len(argv) == 3 and argv[1] == "--selftest":
        selftest(argv[2])
        return 0
    if len(argv) != 2:
        print(__doc__)
        return 2
    with open(argv[1], encoding="utf-8") as fh:
        data = json.load(fh)
    t = time.time()
    try:
        c = verify(data)
    except Rejected as r:
        print(f"REJECTED {r}")
        return 1
    print(f"VERIFIED {data.get('group', 'pgl').upper()}(2,{c.q}): "
          f"R(5,7;4) >= {c.q + 2} ({time.time() - t:.1f}s)")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
