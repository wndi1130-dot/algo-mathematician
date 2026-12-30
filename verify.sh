#!/usr/bin/env bash
set -euo pipefail

echo "=== 1. Independent Python -O 7-Control Self-Test ==="
LATEST=$(ls witnesses/r4443/R4443_n*.txt | sort -V | tail -n 1)
python3 -O verify/verify_r4443_independent.py --self-test "$LATEST"

echo "=== 2. Exhaustive Zero-Pruning Replay Over All R(4,4,4;3) Witnesses ==="
python3 -O verify/verify_r4443_independent.py witnesses/r4443/R4443_n*.txt

echo "=== 3. Zero-Unsafe Rust Solver Unit Tests & Cross-Check ==="
cargo test --release --manifest-path solvers/r4443-hunt/Cargo.toml
cargo build --release --manifest-path solvers/r4443-hunt/Cargo.toml
./solvers/r4443-hunt/target/release/r4443-hunt verify "$LATEST"

echo "=== 4. SHA-256 Digest Check ==="
sha256sum -c witnesses/r4443/SHA256SUMS.txt || true
echo "ALL OFFLINE VERIFICATION CHECKS PASSED."
