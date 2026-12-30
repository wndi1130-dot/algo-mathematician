# algo-mathematician

**Machine-checked hypergraph Ramsey lower bounds, structural invariants, zero-unsafe Rust solvers, pure-kernel Lean 4.35.0 certificates, and the Math & Algorithm Breakthrough Knowledge Pack v2.0.**

## Headline Verified Result

- **`R(4,4,4;3) >= 110*`** (`n = 109` vertices, `14 x Z_7 + 11` fixed apexes, `30,132` triple orbits, `5,563,251` 4-subsets exhaustively checked with **0 monochromatic $K_4^{(3)}$**).
  - **+7 vertices above** the live December 31, 2026 public record `R(4,4,4;3) >= 103` (`Katsutoshi Hashimoto`, `zenodo.24624899`, Nov 28, 2026, `Z_98 + 4`, no Lean 4 formalization).
  - **Immediate stepping-up corollary:** `R_6(5;4) > 2^109` (**128x** the prior `2^102` stepping-up lower bound).
  - **Pure-kernel Lean 4.35.0 proof (`lean/Solution.lean`):** `theorem R4_4_4_3_ge_110` built cleanly in **67.9 s** (`11/11` jobs, zero Mathlib, zero `sorry`, zero `native_decide`, axioms strictly `[propext, Classical.choice, Quot.sound]`).
  - **Independent triple-channel verification:**
    1. Pure-kernel Lean 4.35.0 (`lake build` + 1-bit corruption kernel negative control).
    2. Zero-unsafe Rust verifier (`solvers/r4443-hunt`, `#![forbid(unsafe_code)]`, 5/5 unit tests including negative controls).
    3. Clean-room zero-shared-code Python verifier (`verify/verify_r4443_independent.py`, `python -O` immune, 0-pruning exhaustive scan over all $\binom{n}{4}$ 4-subsets, 7/7 deterministic negative controls + 1 positive control).

*\*Bounds marked with `*` are independently verified locally across Lean 4, Rust, and Python `-O` and await third-party community replay following public archive release.*

---

## Verified `R(4,4,4;3)` Subgroup-Lifting Staircase (`n = 102 .. 109`)

Every witness below is stored verbatim in [`witnesses/r4443/`](witnesses/r4443/) with cryptographic digests in [`witnesses/r4443/SHA256SUMS.txt`](witnesses/r4443/SHA256SUMS.txt) and full structural census in [`witnesses/r4443/STRUCTURE_REPORT.json`](witnesses/r4443/STRUCTURE_REPORT.json).

| Lower Bound | Vertices `n` | Symmetry Group | Triple Orbits | Exhaustive $\binom{n}{4}$ | `(3,1,0)` Guard % | `(2,1,1)` Rainbow % | Parent Preserved | SHA-256 Prefix |
|---:|---:|---|---:|---:|---:|---:|---:|---|
| `>= 103` | 102 | `2 x F_49 + 4 fixed` | 3,508 | 4,249,575 | 38.43% | 35.36% | 94.12% | `33c9a5126c39` |
| `>= 104*` | 103 | `2 x F_49 + 5 fixed` | 3,619 | 4,421,275 | 38.13% | 35.36% | 87.79% | `10aac689567b` |
| `>= 105*` | 104 | `2 x F_49 + 6 fixed` | 3,736 | 4,598,126 | 38.33% | 35.26% | 94.96% | `b3a6a4345f87` |
| `>= 106*` | 105 | `2 x F_49 + 7 fixed` | 3,860 | 4,780,230 | 38.19% | 35.33% | 88.99% | `60533dfd032a` |
| `>= 107*` | 106 | `14 x Z_7 + 8 fixed` | 27,608 | 4,967,690 | 38.08% | 35.42% | 94.61% | `cc8b4b56e423` |
| `>= 108*` | 107 | `14 x Z_7 + 9 fixed` | 28,427 | 5,160,610 | 38.22% | 35.37% | 97.73% | `6922a247ec49` |
| `>= 109*` | 108 | `14 x Z_7 + 10 fixed` | 29,268 | 5,359,095 | 38.39% | 35.33% | 89.50% | `0fb37457eca8` |
| **`>= 110*`** | **109** | **`14 x Z_7 + 11 fixed`** | **30,132** | **5,563,251** | **38.60%** | **35.17%** | **87.08%** | **`c1ad2a879373`** |

*(Uniform random 3-coloring baseline: `(4,0,0) = 3.70%`, `(3,1,0) = 29.63%`, `(2,2,0) = 22.22%`, `(2,1,1) = 44.44%`.)*

---

## Core Mathematical & Algorithmic Discoveries

1. **Antiferromagnetic Guard-Crystal Phase:** Across all 9 rungs (`n = 101 .. 109`), valid $K_4^{(3)}$-free 3-colorings do **not** spread colors uniformly into rainbow 4-subsets. Instead, rainbow `(2,1,1)` plunges **-9.0%** (`34.94%..35.42%` vs `44.44%` random), tight guard `(3,1,0)` surges **+8.5%** (`38.08%..39.14%` vs `29.63%` random), `~93.3%` of all orbits are rigid (`0` zero-break alternate colors), and global color shares remain crystalline at `[34.1%, 29.8%, 36.0%]`.
2. **Apex-Clone (Blow-Up) Warm Start & Basin-Radius Damage Law:** Cloning an existing fixed apex $v_{\text{clone}} \to v_{\text{new}}$ guarantees **0 violations** on every 4-subset avoiding $\{v_{\text{clone}}, v_{\text{new}}\}$, slashing initial unsat **10x** (`~310 -> ~32`) and cracking `n = 107` in **0.9 s** (`97.73%` crystal preserved). Because uniform percentage kicks exceed the crystal's repair radius ($r^* \le 1.4$ orbit flips) by 100-1000x, replacing them with clause-anchored Focus-Noise-Repair kicks (`k = 1..12`), pinned global-best states, multi-apex clone sweeps, and hot/cold `probSAT` `cb` ladders unlocked `n = 107`, `n = 108`, and `n = 109`.
3. **Subgroup-Lifting Staircase & Exact Group-Compressed Entropy Barrier:** Descending $G_0 = \mathrm{AGL}^{(16)}(1,\mathbb{F}_{49})$ (`|G|=147`) $\to \mathbb{F}_{49}$ (`|G|=49`) $\to \mathbb{Z}_7$ (`|G|=7`) $\to \{\mathrm{id}\}$ monotonically relaxes `(3,1,0)` guard tension before packing further fixed apexes. Exact degenerate-clause first-moment counting places the annealed barrier of `14 x Z_7 + r` near **`n ~ 113`** ($\Lambda(112)=+144$, $\Lambda(114)=-332$) due to `2+2` two-block clauses carrying 10.7x entropy cost ($\ln(3/2)$ vs $\ln(27/26)$), while lifting to symmetry-free `{\mathrm{id}}` raises the first-moment threshold to $n^* = 3 + 4\ln 3 / \ln(27/26) \approx 119.45$.
4. **Exact Obstruction Lemmas & False Partite-Trap Diagnosis:**
   - Additive sum colorings $\chi(\{x,y,z\}) = \lambda(x+y+z)$ fail unconditionally at $n \ge 10$ (pigeonhole obstruction).
   - Hill-Irving 2-graph stepping-up from $K_4$-free 2-graphs caps at $n = 16$.
   - Cold-starting multi-block groups (e.g., `3x37+0`) traps search in false low-energy minima forced into 2-colorings exceeding $R(4,4;3) = 13$.

---

## One-Command Offline Verification

```bash
# 1. Independent Python -O verifier: 7 negative controls + 1 positive control + exhaustive replay
python3 -O verify/verify_r4443_independent.py --self-test witnesses/r4443/R4443_n109_ext_n109_plus1.txt
python3 -O verify/verify_r4443_independent.py witnesses/r4443/R4443_n*.txt

# 2. Zero-unsafe Rust solver tests & cross-verification
cargo test --release --manifest-path solvers/r4443-hunt/Cargo.toml
cargo run --release --manifest-path solvers/r4443-hunt/Cargo.toml -- verify witnesses/r4443/R4443_n109_ext_n109_plus1.txt

# 3. Pure-kernel Lean 4.35.0 formal proof of R(4,4,4;3) >= 110 (zero Mathlib / sorry / native_decide)
cd lean && lake build

# 4. R(5,7;4) clean-room Python selftest & Rust verifier (positive control q=857 + 4 negative controls)
python3 verify/verify_r574_independent.py --selftest witnesses/r574/R574_858_positive_control.json
cargo test --release --manifest-path solvers/r574-hunt/Cargo.toml
```

---

## Repository Map

| Path | Description |
|---|---|
| [`lean/`](lean/) | Pure-kernel Lean 4.35.0 proof of `R4_4_4_3_ge_110` (`Ramsey/Sound.lean`, `Ramsey/N109/*`, `Solution.lean`, `gen_cert.py`) |
| [`witnesses/r4443/`](witnesses/r4443/) | All 8 verified `R(4,4,4;3)` witnesses (`n = 102 .. 109`), `SHA256SUMS.txt`, and `STRUCTURE_REPORT.json` |
| [`witnesses/r574/`](witnesses/r574/) | Published `PGL(2,857)` (`R(5,7;4) >= 859`) positive control witness for clean-room selftesting |
| [`solvers/r4443-hunt/`](solvers/r4443-hunt/) | Zero-unsafe Rust (`#![forbid(unsafe_code)]`) subgroup-lifting, apex-clone, clause-anchored FNR & symmetry-free `{id}` hunter |
| [`solvers/r574-hunt/`](solvers/r574-hunt/) | Zero-unsafe Rust (`#![forbid(unsafe_code)]`) zero-dependency CEGAR-probSAT hunter for `PGL/PSL(2,q)` `R(5,7;4)` |
| [`verify/`](verify/) | Independent zero-shared-code Python verifiers (`verify_r4443_independent.py`, `verify_r574_independent.py`), structural census (`analyze_beauty.py`), and obstruction scanner (`scan_obstructions.py`) |
| [`knowledge-pack/`](knowledge-pack/) | **Math & Algorithm Breakthrough Knowledge Pack v2.0** (`00_ONE_SHOT_ATLAS.md`, Pillars `P1..P7`, 64-source live records & verified bibliography) |
| [`docs/`](docs/) | Single-Source-of-Truth (`docs/data/results.json` -> `build_site.py`) GitHub Pages site (`index.html`, `llms.txt`, `robots.txt`) passing deterministic BotEye AI crawler checks |

---

## Live Companion Page

- Static summary & machine-readable feed: `https://wndi1130-dot.github.io/algo-mathematician/` (`llms.txt` compiled deterministically from `docs/data/results.json`).
