# 00_ONE_SHOT_ATLAS · 수학 난제 · 알고리즘 돌파 통합 지식 팩 (v2.0, 2026-12-31)

> **읽는 법:** 처음 보는 AI 에이전트는 이 문서 한 장을 30초 안에 읽고 **7단계 엔트로피 감축 파이프라인 (Stage 0 → 6)** 순서로 난제의 혈(최대 엔트로피 병목)을 뚫습니다.
> **핵심 테제 (v2.0):** 돌파는 무작위 시행착오가 아니라 **잔여 불확실성 비트($\Delta H$) 감축 공학**입니다. 매 단계는 (1) 라이브 기록표 대조 → (2) 양화사·장애물 소거 → (3) 부분군 승격 계단 & 에이펙스 복제 → (4) 지연 CEGAR & Moonshot Hillclimbing → (5) 7종 음수 대조군 독립 검증 → (6) 순수 커널 Lean 4(`decide +kernel`)로 $\Delta H \to 0$을 닫습니다.
> **엄밀성 규칙:** `[V]`=1차 원문·API·실행 직접 확인 / `[?]`=추정·미검증 / `OPEN`=미해결. 가짜 증명·가짜 arXiv/URL·미검증 부동소수 기록 0건.
> **교차 통합 (`[V]`):** `D:\astra-breakthrough-atlas\`(읽기 전용) + 멀티모델 플릿 실증(Opus 5.6/5.5, Sonnet 5.6, Gemini 3.1 Pro/3.8 Flash, DeepSeek-1214, GLM-5.4) + 2026-12-30/31 실시간 스윕(`hexagonmath.org`·`data.palomar-registry.org`·Zenodo·GitHub) + 본 연구소 실측 돌파(`R(4,4,4;3) >= 109` 등) 통합.

---

## 0. 착수 전 60초 필수 관문: **실시간 기록표 대조 (Stale-Record Trap 차단)**

2026년 프론티어에서는 **6개월 전 논문 수치도 이미 낡아 있습니다 `[V]`**. 본 연구소 실측 교훈:
- `arXiv:2606.31182`(2026-06)의 $C_{1a} \ge 1.2937$, $C_{1b} \ge 0.37912$를 쫓을 뻔했으나, `teorth/optimizationproblems` 실시간 표(2026-12-30 확인 `[V]`)는 이미 $C_{1a} \ge 1.38$ (`1.44001634*`), $C_{1b} \ge 0.38063623$ (`0.3807603100*`)!
- `arXiv:2611.25143`(2026-11-18)의 $R(5,5;3) \ge 99$ 역시 8일 뒤 `arXiv:2612.00040`(2026-11-26)에서 $R(5,5;3) \ge 101$, $R(5,7;4) \ge 859$로 갱신 `[V]`!

**규칙:** CPU를 1분이라도 쓰기 전에 반드시 (1) `teorth/optimizationproblems`, (2) Radziszowski Dynamic Survey(Ramsey), (3) `codetables.de`(부호/QECC), (4) OEIS, (5) 최근 60일 `export.arxiv.org` API, (6) **Palomar Registry JSON API (`data.palomar-registry.org/api/v1/results`)**, (7) **`hexagonmath.org`**, (8) **Zenodo / GitHub 최신 인증서(예: `quantavane`, `heht24-cyber`, `mvanhorn`)**를 모두 확인합니다!
> **교훈(2026-12-30 실측 `[V]`):** `arXiv`만 확인하고 `R(6,6;4) ≥ 621`을 세계기록 후보로 오인할 뻔했으나, `hexagonmath.org`(`633`, 12-03), `zenodo.24624899`/`24918814` & `PALOMAR-2026-12-07-000065`(`685`, `PGL(2,683)` pure-kernel), `hallintelligence.ai`/`zenodo.24933025`(`R(6,6;5) ≥ 89`, `AGL(1,83)+5`, 12-07)가 이미 등록되어 있었습니다!

---

## 1. 30초 문제→돌파 레버 결정 트리 (Quantifier-First Decision Tree)

```text
[입력: 미지의 수학 난제 / 알고리즘 최적화 문제]
 │
 ├─ GATE 0: "정말 AI/LLM이 필요한가?" (Fake-Moat Check)
 │    평가 1회 << 제안 1회(µs~ms) & 소수점 끝자리 미세 연마인가?
 │    └─ YES → LLM 루프 버리고 zero-unsafe Rust/AVX2/SIMD + 고전 최적화/probSAT 직행!
 │             (예: Kissinger d=32..39 [2611.03682], C1a/C1b 소수점 연마, Heilbronn 내부 루프 [2611.38364])
 │
 ├─ GATE 1: 양화사(Quantifier) 분리
 │    ├─ ∃ (구성·반례·하한·상한 예시 찾기) → GATE 2 (PRIMAL)
 │    └─ ∀ (모든 대상에 대한 부등식·불가능성·정리 증명) → GATE 3 (DUAL / PROOF)
 │
 ├─ GATE 2: PRIMAL (∃) — 표현 압축이 성패의 90%
 │    ├─ (2a) 비자명 대칭군 G 존재? (회전·아핀 Z_n·PGL(2,q)·PSL(2,q)·준순환)
 │    │    → 먼저 불변 강제 장애물(obstruction) 검사!
 │    │      (예: PGL(2,q)는 q≥5에서, AGL(1,p)는 p≡1(mod 6)에서 5-부분집합 단색 K_6^5 강제 → 즉시 기각!
 │    │           p≡5(mod 6)만 생존 [2611.25143 Lemma 12])
 │    │    → 통과 시 궤도(orbit) 몫공간 + 자기보수(color-swap, 변수 반감)로 압축:
 │    │      - PGL(2,q): 100비트 테이블, (q-2)(q-3)(q-4)/720 NAE-SAT 절 [2611.25143]
 │    │      - PSL(2,q), q≡3(mod 4): 좁은 계급(변수 +25~30% 확장: q=199→43, 599→125, 751→158) [V]
 │    │      - 논문 부록 궤도 수 주의: "32 orbits"가 색0만 의미할 수 있음 (C_37: 색0=32, 전체=78) [V]
 │    │    → NAE-SAT 고속 엔진 & 절제실험 교훈(본 연구소 실측 [V]):
 │    │      1. `(len<<4)|ones` 단일 바이트 + 증분 `brk/mk` → 4~10배 고속화
 │    │      2. `zero-break` 우선 + 정확 `1-flip/2-flip` 탈출 (601/613/617/619 해결!)
 │    │      3. `cb` 날카로운 상전이: AGL(1,83)∪{∞} `cb=3.5→best=123` vs `cb=3.6→best=2`!
 │    │      4. Sparse PAWS는 희소 `AGL(1,83)∪{∞}`(hot<=160, cur<=12)에서 역효과(`best=2→10`) [V]
 │    │         → 반드시 동일 문제 A/B 절제실험으로 검증!
 │    │    → Lean 4 핵심 교훈(본 연구소 `PglRamseySound.lean` [V]):
 │    │      - `h_inv` 테이블만으로 Z/qZ가 체임을 3줄 증명 (별도 소수성 정리 불요!)
 │    │      - 동차좌표 `det`/`crHom` 사용 시 `pRecip=(y,x)` 2줄(64-케이스 분기 제거!)
 │    │      - 증명 보조정리는 배열 리터럴과 분리해 다형으로 작성 → 7.8s `LAKE_RC=0`!
 │    ├─ (2b) 전역 결합 제약(분할·색칠·타일링)인가?
 │    │    → 탐욕(greedy) 금지! (WS(5): FunSearch greedy 195 vs 전역 SAT 207 [2611.22032])
 │    │    → CDCL(CaDiCaL/Kissat) / PB / NAE-probSAT 직행
 │    ├─ (2c) 연속/비평활 최적화(점 배치·계단함수·텐서)인가?
 │    │    → 활성집합(active-set) 1점 LP 재배치 → Clarke min-norm 상승 → 스트레스 가중 ruin-and-recreate
 │    │      → 신뢰영역 SLP(무손실 제약 축소) → 고정밀 활성계 풀이 → 유리수/정수 엄밀 검증 [2611.38364]
 │    │    → 격자 미세화 함정: 2배 분할(even-shift) 영공간 교착 시 엇갈린(staggered) 블록 평균 고정 갱신!
 │    └─ (2d) "생성 프로그램/대수 패밀리"가 산출물인가?
 │         → 먼저 **Hill Sampling**(최고 검증 해에만 조건부 반복 편집) [2609.25510]
 │         → 정체(plateau) 시에만 구조화된 전략 전환 / 아일랜드 진화(ShinkaEvolve/LinCodeEvolve/MILO)
 │
 └─ GATE 3: DUAL / PROOF (∀) — 증명 가능한 유한 핵심으로 압축
      ├─ (3a) 점근 밀도 / 금지 부분그래프(Turán형)인가?
      │    → Razborov Flag Algebra SDP → 유리수 LDL^T 인증서 → Lean 4 `flag_certificate` [2607.23500]
      │      (단, 유한 n 정확값 ex(Q_7,C_4)=304 등은 국소 개수 + SAT 반증으로 분리! [2611.27284])
      ├─ (3b) 연속 함수 부등식 / 날카로운 상수 하한인가?
      │    → 볼록 완화(Bochner-Toeplitz, 국소화 가중치, Fejér-Riesz, 모멘트 행렬)
      │      + **Dual-Agent 루프**(코딩 에이전트 제약 제안 ↔ 이론 에이전트 반례 탐색·타당성 검증)
      │      + 외향 반올림 구간 산술(Cholesky + Weyl 잔차) 쌍대 가능점 인증 [2606.31182]
      │      ※ 주의: 비대칭 극값 함수가 존재하므로 근거 없는 우함수(even) WLOG 가정 절대 금지!
      ├─ (3c) 유한 이산 불가능성(UNSAT) / 개수 세기(#SAT)인가?
      │    → UNSAT: 대칭 깨기 + CaDiCaL → **lrat-catcher** 스트리밍 Lean 정리(174 TB 가능, 메모리=생존절) [2607.00815]
      │    → PB/절단평면: **PBLean / pb-catcher** (VeriPB → Lean 4) [2602.08692]
      │    → 정확 개수 세기: d4 CPOG → **count-catcher** (양방향 F⇔C + 회로 타당성 + 인코딩 보조정리) [2610.36196]
      ├─ (3d) 대수적 랭크 / 다항식 부등식인가?
      │    → 치환법(Wang substitution → 유한 부분공간) + DP/CP 전수 탐색 + ~1,000줄 Lean 감사 표면 [2612.19539]
      │    → 다중 블록 유리수 Positivstellensatz + Schur 보수 + Lean 4 내보내기 [2612.41536]
      └─ (3e) 일반 정리·추측 증명인가?
           → Lean 4 / Formal Conjectures 문장 동결 [2605.13171] → 부분목표 분해(DeepSeek-Prover-V2 /
             Goedel-Prover-V2 / Aristotle) → **Refuto** 해석 기반 오형식화 감사 [2612.29792]
```

---

## 2. 최소 엔트로피 5대 진단 질문 (CPU 낭비 전 병목 노출)

1. **양화사·방향:** 지금 찾으려는 것이 `∃`(구성/상·하한 예시)인가 `∀`(전칭 부등식/불가능성)인가? Primal과 Dual 중 **경쟁이 적고 갭이 큰 쪽**은 어디인가?
2. **표현 압축비:** 대칭군·불변량·치환법·모듈러 몫공간을 씌우면 탐색 공간 크기가 $10^k$배 줄어드는가? 그리고 그 대칭군이 금지 구조를 **강제(obstruction)**하지 않는가?
3. **평가기·검증기 비용:** 후보 1개 검증이 ns/µs인가 초/시간인가? `eval_cost ≪ proposal_cost`면 LLM은 **초기 아이디어·인코딩 설계·정체 탈출**에만 쓰고 내부 루프는 **Rust**에 넘깁니다.
4. **탐색 병리(Search Pathology) 위험:** 이전 시도가 **RR**(중복 재발견: 조상 요약 메모리로 28% 절감 `[2612.05687]`) 또는 **PGNS**(근거 빈약 다음 단계)에 빠질 구조인가? 탐욕 알고리즘이 비가역 국소 결정으로 막히는가?
5. **최종 인증 사다리:** 이 문제의 **가장 강한 기계 검증 수단**은 무엇인가?
   - 최상: Lean 4 표준 공리만(`[propext, Classical.choice, Quot.sound]`, `sorry` 0, `native_decide` 0) + 원문 명제 직접 연결 (`2607.23500`, `2612.41536`, `teorth/optimizationproblems` Palomar)
   - 차상: `lrat-catcher` / `pb-catcher` / `count-catcher` (컴파일러·런타임 TCB 명시!)
   - 실전 최강: **코드 미공유 독립 2종 무부동소수(zero-float) 정수/유리수/구간산술 검증기 + SHA-256 + planted negative control 전원 거부** (`teorth/optimizationproblems` `C1a`/`C1b`/`C1c` 표준)

---

## 3. 6대 돌파 기둥 (요약 인덱스 → 상세 카드 `pillars/P1..P6`)

| 기둥 | 핵심 무기 | 대표 1차 근거 `[V]` | 상세 카드 |
|---|---|---|---|
| **P1 쌍대성·볼록완화·SoS** | Dual-Agent(코딩↔이론), Bochner–Toeplitz, Fejér–Riesz, Positivstellensatz, 외향 구간산술 | `2606.31182`, `2612.41536` | [P1_duality_convex_sos.md](pillars/P1_duality_convex_sos.md) |
| **P2 불변량·장애물·치환 축소** | Wang 치환법, 산술 구조(Golod–Shafarevich), Kummer carry 수, 유한 기반 귀납 | `2612.19539`, `2605.20695`, `2601.07421`, `2609.14393`, `2612.04894`, `2612.07791` | [P2_invariants_substitution_reductions.md](pillars/P2_invariants_substitution_reductions.md) |
| **P3 대칭 몫·SAT/PB/#SAT 인증** | 아핀/PGL/PSL 궤도 표, NAE-probSAT, `lrat-catcher`, `PBLean`, `count-catcher`, Burnside | `2611.25143`, `2612.00040`, `2611.22032`, `2607.00815`, `2602.08692`, `2610.36196` | [P3_symmetry_orbits_sat_certificates.md](pillars/P3_symmetry_orbits_sat_certificates.md) |
| **P4 Flag Algebra·유리수 SDP** | 앙상블 의미론, root-plantability, Flagmatic→Lean `decide +kernel` + 유리수 `LDL^T` | `2607.23500`, `2611.27284`, `2612.20719` | [P4_flag_algebras_rational_sdp.md](pillars/P4_flag_algebras_rational_sdp.md) |
| **P5 비평활·탈출·Hill vs 진화** | Hill Sampling 우선 기준선, 활성집합 LP, min-norm 상승, ruin-and-recreate, MILO/HarnessTTT, RR/PGNS | `2609.25510`, `2611.38364`, `2612.05687`, `2609.38349`, `2610.17370`, `2608.16884`, `2609.37056`, `2601.16175`, `2511.23473`, `2509.19349` | [P5_optimization_escape_hill_vs_evo.md](pillars/P5_optimization_escape_hill_vs_evo.md) |
| **P6 반증·오형식화·교차검증** | `Refuto`(Padoa 분리), `SpecGuard`, `QEDCheck`, 이중 무부동소수 검증, TCB 감사 | `2612.29792`, `2610.09159`, `2612.38572`, `2605.13171`, `2612.04412`, `2612.17067` | [P6_verification_refuto_qedcheck_tcb.md](pillars/P6_verification_refuto_qedcheck_tcb.md) |
| **P7 부분군 계단·엔트로피·Moonshot** | $\Delta H(G)$ 범함수, AP4 차비 장애물, 에이펙스 복제(`0.9s` 돌파), 가드 결정·거짓 분할 진단, 균형 트리 `decide +kernel`, Moonshot Hillclimbing | 본 연구소 실증 (`R(4,4,4;3) >= 109`, `STRUCTURE_REPORT.json`, `moonshot` 프로토콜) | [P7_subgroup_staircase_moonshot_entropy.md](pillars/P7_subgroup_staircase_moonshot_entropy.md) |

---

## 4. 무관용 10점 가짜 돌파 차단기 (하나라도 실패하면 "기록" 호칭 금지)

1. **정확 산술 재검증:** 부동소수점 거리·면적·합성곱 결과를 최종값으로 채택 금지. 정수·유리수·외향 구간산술로 전수 재확인 (`2611.01906`, `2611.03682`, `2611.38364`, `2606.31182`).
2. **보수적 반올림 방향:** 하한은 **내림(floor)**, 상한은 **올림(ceil)** (`C1a` TogetherAI `1.502862`→`1.502863` 수정 실례 `[V]`).
3. **끝점·엄밀 부등호·정규화:** `<` vs `≤`, `inf` vs `min`, `lim` vs `limsup`, 지수/분모 정의(`n 2^{n-1}` 등) 원문 1:1 대조.
4. **오프바이원(Off-by-one) 감사:** $n$점 채색 ⇒ $R \ge n+1$! `{1..207}` 양끝 포함 여부, `[n,k,d]` 순서, 0-index/1-index lag 대조.
5. **Lean 공리·TCB 감사:** `#print axioms` 결과를 **화이트리스트 `{propext, Classical.choice, Quot.sound}`**로 검사 (`ofReduceBool` 블랙리스트만 쓰면 `*.native_decide.ax_1_1` 누락!). 컴파일드 체커/`native_decide` 사용 시 TCB 확대 명시.
6. **오형식화(Misformalization) 방어:** `Refuto` 교훈 — Lean 정의 `r-degeneracy`를 **`r=0`에서** 모든 그래프 허용으로 망가뜨려도 **812개 정리가 그대로 컴파일됨** `[V]`! 비자명 모델·Padoa 분리·경계 사례($n=0,1$) 브루트포스 테스트·원문 대조 독립 수행.
7. **대칭성·축소 방향 감사:** 그룹 생성원 불변성, 고정점, 안정자(stabilizer) 중복 계산(Burnside!), 축소 보조정리(`reduction_lemma`)의 방향(동치/상한/하한/점근) 분리, 탐색 전 단위절(unit-clause) 장애물 선검사 필수.
8. **최신 선행 기록 스윕:** `teorth/optimizationproblems`·Radziszowski·`codetables.de`·OEIS·arXiv 최근 60일·**`data.palomar-registry.org`**·**`hexagonmath.org`**·Zenodo/GitHub 모두 확인.
9. **검증기 자체 검증(Mutation Testing):** CPOG 비검증 체커가 틀린 개수를 냈고 검증 체커조차 미증명 보조정리 2개에 의존했음 `[V]` (`2610.36196`). **고의로 망가뜨린 음수 대조군(negative controls) 3개 이상을 정확한 실패 사유(S4 vs K6 vs 길이 vs 소수성)까지 단언(assert)**하고, 서로 다른 알고리즘/코드의 2개 구현이 일치해야 통과!
10. **끝단 대상 동일성 & 재현성:** 전처리된 CNF/인코딩이 아니라 **원래 수학 대상(`Fin N`)**에 대한 정리를 명명하고, 증서 SHA-256 + 오프라인 단일 명령 재생 + 단순 기준선(Hill Sampling) 대조 기록 (`2612.38572` 실태: AI 과학 번들 77.6%가 verify 훅 없음, 오프라인 재현 가능 비율은 **적격 번들 276개 중 14개 = 5.1%** `[V]`).

---

## 5. 2026년 AI 수학 파도의 6대 사각지대 (다음 돌파 기회)

`swarm_01` GLM-5.4 분석(`[V]` 코퍼스 진단 + `[?]` 외부 문헌 추가 확인 필요):
1. **해석학·스펙트럼·PDE:** 이산 조합론 편중; 고유값·연산자·조화해석(Restriction/Kakeya) 이중 인증 공간이 거의 비어 있음.
2. **대수적 정수론·산술기하:** 단위거리 반증(`2605.20695`)이 Golod–Shafarevich·Ellenberg–Venkatesh로 뚫었음에도 도구화(LMFDB/타원곡선/유군 탐색)가 거의 없음.
3. **검증된 컴퓨터 대수(CAS):** SAT/LRAT/#SAT/Flag SDP 인증기는 폭발했으나 Gröbner 기저·Resultant·CAD·대수적 수 → Lean 다리가 취약.
4. **불가능성·장벽(Barrier) 정리:** "더 밀어붙이기"만 있고, 왜 LP/SoS/Flag hierarchy나 대칭군이 막히는지 증명하는 메타 정리 부재.
5. **인코딩/재정형화 자동 탐색:** MILO는 *하네스*를 진화시키지만, 수학적 *표현·대칭군·완화 패밀리* 선택은 여전히 인간 수작업에 의존.
6. **이론 생성 목표화:** 상수 소수점 표 행(table row) 갱신 중심 → 재사용 가능한 새 보조정리·추측 클래스 발견으로 목적함수 확장 필요.

---

## 6. 실시간 핵심 상수·미해결 목록 & 부속 문서

- 실시간 기록 스냅샷: [ledgers/LIVE_RECORDS_20261230.md](ledgers/LIVE_RECORDS_20261230.md)
- 검증된 2024–2026 1차 문헌 색인: [ledgers/VERIFIED_BIBLIOGRAPHY_2024_2026.md](ledgers/VERIFIED_BIBLIOGRAPHY_2024_2026.md)
- **단일 PC 실증 검증 & 진행 중 탐색 (2026-12-30, Opus 감사 후 과장 정정 반영 `[V]`):**
  - `experiments/ramsey-orbit/` + `experiments/verify-cleanroom/` + `lean/Cert_q619.lean` — **$R(6,6;4)$ `arXiv:2611.25143`(`601`) 재현·초과 검증물 4건 (`q=601, 613, 617, 619`)**:
    - **세계기록 아님 정정 `[V]`:** `hexagon:2612.00301v1`(12-03, `633`) 및 `zenodo.24624899`/`24918814`(`PALOMAR-2026-12-07-000065`, `685`, `PGL(2,683)` pure-kernel Lean 4)가 이미 존재! (Reddit 12-26 `711` `[?]`).
    - 검증 범위 구분: **`q=619`**만 Lean 4 인증서(`Cert_q619.R664_ge_621`, `native_decide.ax_1_1` TCB 명시, `Fin 620` 다리 추가 예정) + `verify-cleanroom` + Python `cr_direct`; **`q=601, 613, 617`**은 3종 검사(탐색기 자체 + `verify-cleanroom` + Python).
    - 검증기 음수 대조군 버그(Opus 감사 적발) 전량 수정 완료 (`verify_pgl_k6_independent.py` 4/4, `verify-cleanroom` 5/5 정확한 실패 사유 단언!).
  - **`experiments/r4443-hunt/` (`R(4,4,4;3) >= 109` — 공개 선행 `103` 대비 `+6` 실증 돌파 `[V]`, 제3자 재현 대기 `*`)**:
    - He Haotian의 `n=101` (`2×AGL^(16)(1,F_49)+3`, `m=1,162`)에서 부분군 승격 계단(`2×F_49+4..7` → `14×Z_7+8..10`) + 에이펙스 복제 워밍업(`u0: 291→30`) + 위반절 앵커 FNR + 고온/저온 `cb` 탈출로 **`n=102..108` (`R(4,4,4;3) >= 103..109`) 7단계 연속 돌파**!
    - 모든 단계 `python -O` 7종 결정론적 음수 대조군 독립 검증 통과 (`n=108`: `checked4=5,359,095`, `tri_inv=204,156`, `0.56s`, `0` 오류).
    - 반강자성 가드 결정 불변량 실측(`(3,1,0)=38.1~38.4%`, `(2,1,1)=35.3~35.4%`, `93.3%` 잠금, `89.5~97.7%` 모 결정 보존) 및 `n >= 110` 등반 + 순수 커널 Lean 4(`lean_r4443_v2/`) 진행 중.
  - **`experiments/r574-hunt/` (`R(5,7;4) >= 861+`)**: `PGL/PSL(2,q)` 지연 $K_7$ 비트셋 오라클 CEGAR 구축 진행 중 (`arXiv:2612.00040` `859` 기준선).
  - `experiments/ramsey-psl4/` — `(6,6;4)` 전용 `PSL(2,q)` ($q\equiv 3\pmod 4$, `2611.25143`은 `(5,6;4)`에만 사용; 독립 검증기 별도 구축 필요).
  - `experiments/ramsey-agl5/` — `AGL(1,p)` `R(6,6;5)` 탐색기 (`AGL(1,83)+5` = `89`는 `hallintelligence.ai`/`zenodo.24933025`가 선점; 후속: `AGL(1,83)+6`, `A_p^+` $p\not\equiv 1\pmod{12}$).
  - 추가 미격파 후보: **`R(5,7;4) ≥ 860+`** (`PGL(2,859/863)`, `R(7,9;5) > 2^{N-1}` 직결!), `WS(5) ≥ 208` / `WS(6) ≥ 651`, `teorth` 고갭 상수 (`C_1d`, `C_53`, `C_29`).
