# P4 · Flag Algebras & 정확 유리수 SDP 인증서

## 핵심 원리 (`arXiv:2607.23500`, `2611.27284`, `2612.20719` `[V]`)
- **Razborov Flag Algebra:** 금지 부분그래프 $F$를 피하는 **모든 충분히 큰 그래프**의 밀도 부등식을, 유한 크기의 부분 레이블 그래프(flag) 곱·평균화(downward operator)와 양정치 행렬(SDP) 인증서로 환원한다.
- **`lean-flag-algebras` (`taeyool/lean-flag-algebras-release`, KAIST·IBS·KIAS, `2607.23500` `[V]`):**
  - **핵심 아키텍처 — `flag_certificate` 전술:** 외부 `Flagmatic` SDP JSON을 **비신뢰 힌트 데이터**로만 읽어들이고, 정리는 소스 파일에 고정! Elaboration 시점에 밀도 계산·대수 정규화·**정확 유리수 `LDL^T` 양정치성**을 전부 **Lean 커널(`decide +kernel`)**로 검사.
  - **신규 메타이론 — Ensemble Semantics & Root-Plantability:** 금지 가족마다 별도 대수를 만들지 않고 전체 그래프의 단일 대수를 유지하며, 극한 해석 시점에만 무작위 레이블 극한으로 제약을 부과. `blowupClosed_root_plantable`, `clone_root_plantable`는 동치지만, **`C_5`-free는 간선 타입에서 root-plantable하지 않음을 반례로 증명**(`c5free_edge_not_rootPlantable`).
  - **공리 순수성:** 7개 Turán/밀도 상한 + Mantel·Erdős 오각형(`π(C_5; K_3) = 24/625`) 전부 **`sorry` 0, `native_decide` 0, 표준 공리 3종만**(`[propext, Classical.choice, Quot.sound]`).

## 메모리·연산 현실 체크 (`lean-flag-algebras` README 실측 `[V]`)
- **경고:** 커널 `decide +kernel` 6정점 비트마스크/인증서 검증은 **극심한 RAM을 요구**한다!
  - `ErdosPentagon`: ~45분 / **43 GB RAM**
  - `K5freeEdge`: ~27분 / **30 GB RAM**
  - `C5freeEdge`: ~18분 / **27 GB RAM**
  - 6정점 기본 모듈 6개: 각 26–37 GB (직렬 빌드 필수).
- **교훈:** 32 GB 이하 노트북에서는 **소규모(4–5정점) 커널 검증** 또는 **외부 유리수 `LDL^T` 독립 검증기**(Rust/Python BigRational)를 먼저 쓰고, 6정점 Lean 커널 빌드는 고용량 노드/스트리밍 분할을 사용한다.

## 2026 최전선 확장 (`2611.27284`, `2612.20719` `[V]`)
- **`ex(Q_n, C_4)` (`2611.27284`):** 좌표면(coordinate face) flag algebra + 고득점 7차원 면의 rooted extension 빈도로 점근 밀도 **`< 0.59088405`**(Baber `0.60318` 돌파). 유한 `Q_7=304`, `Q_8=682`는 국소 개수 + SAT 반증으로 분리!
- **볼록 $k$-각형 (`2612.20719`, Choi·Lidický·Kim·Joo, 2026-12-13):** `k=4`(직선 교차수): AlphaEvolve/OpenEvolve로 `n ≤ 100` 미결 72개 중 **55개 상한 갱신**! `k=5,6`: Flag algebra로 점근 하한 `c_6`를 **72% 이상** 대폭 개선!

## 5단계 실행 레시피
1. 유한 `n` 정확값과 점근 극한(`n→∞`)을 **엄격히 분리**한다.
2. 대상 그래프/기하/하이퍼큐브 가족에서 `root-plantability` / 대칭 타입을 확인한다.
3. 부동소수 SDP(SCS/MOSEK/Clarabel 등)로 후보 행렬을 찾은 뒤, 유리수 근사 + **정확 유리수 `LDL^T` / Schur 보수**로 `D ≥ 0`를 검증한다(미충족 시 반올림·재정규화 반복).
4. 상한 인증서 + 하한 구성(별도 탐색기)의 **갭**을 추적한다.
5. `flag_certificate` 스타일로 고정된 Lean 정리에 비신뢰 JSON만 주입해 커널 검증(RAM 예산 초과 시 Rust 유리수 체커 + 분할 모듈화).
