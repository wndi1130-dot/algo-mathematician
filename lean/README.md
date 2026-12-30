# Pure-Kernel Lean 4.35.0 Certificate for R(4,4,4;3) >= 110

This standalone Lean 4 package formally verifies the theorem `R4_4_4_3_ge_110` (`Fin 109`, zero monochromatic $K_4^{(3)}$ in a symmetric 3-coloring of all $\binom{109}{3} = 209{,}934$ triples) using **only Lean `Init`**:

- **Zero Mathlib**
- **Zero `sorry`**
- **Zero `native_decide`**
- **Strict standard axioms only:** `[propext, Classical.choice, Quot.sound]` (audited via `#print axioms R4_4_4_3_ge_110`)

## Package Layout

| File | Role |
|---|---|
| `Ramsey/Sound.lean` | Hand-written generic soundness proof for block-cyclic (`Z_p` on `m` blocks + fixed apexes, including symmetry-free `p = 1`) 3-colorings of triples |
| `Ramsey/N109/Data.lean` | Generated bit-packed color table for `R4443_n109_ext_n109_plus1.txt` (`14 x Z_7 + 11` fixed points) |
| `Ramsey/N109/Shard0..5.lean` | Six balanced shards checked inside the Lean kernel via `decide +kernel` |
| `Solution.lean` | Direct `Fin 109` existential theorem `R4_4_4_3_ge_110` + `#print axioms` |
| `gen_cert.py` | Untrusted certificate generator (the Lean kernel re-checks every claim) |

## Reproducing the Proof

```bash
lake build
```

Measured clean build time on Lean `v4.35.0-rc1` (`LEAN_NUM_THREADS=2`): **67.9 s** (`11/11` jobs, exit 0, zero warnings).

Expected axiom output from `Solution.lean`:

```text
'R4_4_4_3_ge_110' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Certifying Additional Witnesses

`gen_cert.py` converts any witness file in `../witnesses/r4443/` (block-cyclic `Z_p` or symmetry-free `p = 1`) into a sharded pure-kernel Lean proof:

```bash
python gen_cert.py --shards 6 --build ../witnesses/r4443/R4443_n109_ext_n109_plus1.txt
```

## How the Soundness Proof Works (`Ramsey/Sound.lean`)

1. **Intrinsic symmetry and shift invariance (`key_swap12`, `key_swap23`, `key_shift`):** `col a b c` evaluates the table at the lexicographically minimum `Z_p`-translate of `{a, b, c}`. Symmetry and shift invariance hold algebraically for *every* table `Cert`, eliminating any trusted table-invariance check.
2. **Representative reduction (`no_mono_of_min`, `sh_gt`, `no_mono_of_sorted`):** Every 4-subset rotates and sorts to `a < b < c < d` with `a` a block representative or fixed point.
3. **Bit-parallel $K_4^{(3)}$ refutation (`chkB`, `far_testBit`, `chk_sound`):** For each `(a, b, c)` with color `k`, a single bitwise AND of three `n`-bit masks (`msk (idx a) b k`, `msk (idx a) c k`, and rotated row `far b c k`) shifted right by `c + 1` must equal `0`, refuting all `d > c` simultaneously.
4. **Minimal table-consistency check (`key_rep`, `chkC`, `D_eq_col`):** Outside `a`'s block, `D = col` is proved algebraically; `chkC` checks only the small set of same-block rows.
