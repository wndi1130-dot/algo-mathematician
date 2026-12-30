# P5 · 비평활 최적화 · 활성집합 탈출 · Hill Sampling vs 진화/TTT

## 1. 핵심 실증 결과: **복잡한 스캐폴드 전에 Hill Sampling부터!** (`arXiv:2609.25510` `[V]`)
- `Hill Sampling`(동결 LLM, **현재 최고 검증 해 하나**에만 조건부로 반복 편집 샘플링):
  - **순위:** `Hill Sampling > Repeated Sampling > ES(lr=0) > ES(LLM 가중치 학습)`.
  - 원시 모델 가중치 ES 학습은 학습률 0인 무작위 섭동보다도 **열등**했다.
- **규칙:** 아카이브·아일랜드·진화·TTT를 붙이기 **전에** 반드시 같은 검증기 호출 예산으로 **Hill Sampling 대조군**을 먼저 측정하라!

## 2. 구조화 진화 / TTT가 실제로 이기는 4가지 조건
1. **하네스 자체 탐색 (`2609.38349` MILO `[V]`):** 아일랜드 계통 메모리 + **거부된 변이를 음수 증거로 저장** + 종분화/이식/커리큘럼 재조정 → Terminal-Bench 2.1 `86.1±2.0%` (-26% 토큰), EinsteinArena `M: 0.3808586→0.3808568`, `C1a`, `C1d`.
2. **동결 실행기 + 제안기 학습 (`2610.17370` HarnessTTT `[V]`):** gap-normalized 보상 + RLOO + max-sharpening → 9B 제안기가 OpenEvolve 11/11 전승, 찾은 하네스가 GPT-5.5로 전이!
3. **표본 효율 극대화 (`2509.19349` ShinkaEvolve `[V]`):** 탐색-활용 균형 부모 샘플링 + 코드 신규성 거부 샘플링 + 밴딧 LLM 앙상블(150샘플 원 패킹).
4. **정체 시 전략 전환 + 대수 패밀리 홉 (`2609.37056` LinCodeEvolve `[V]`):** 이진 선형 부호 plateau 탐지 + 정수론 힌트(`170=2×85`, `x^85-1` 인수분해) → 7개 신기록 / 22개 테이블 갱신!
   - ※ `TTT-Discover`(`2601.16175`)·`ThetaEvolve`(`2511.23473`): 단일 문제 테스트타임 RL로 `M: 0.380876`, 원 패킹 `2.63598308` 달성 `[V]`(단, GPU 인프라 비용 고려).

## 3. 비평활(Nonsmooth) / 연속 극값 **탈출 연산자 사다리** (`2611.38364` Heilbronn 218/294 기록 `[V]`)
LLM 없이도 단일 노트북(M5 Pro) + Rust/C로 100% 재현 가능한 최강 고전 파이프라인:
1. **단일 표 연동:** 인접 `n ± 1`과 변형(정사각형↔삼각형↔볼록껍질) 간 **warm-start 전파**.
2. **1점 재배치 LP** (활성 삼각형 고정, 단조 개선, 초고속).
3. **Clarke min-norm 상승:** 비평활 꼭짓점(kink)에서 활성 제약 기울기 볼록껍질의 최소 노름 원소 방향으로 상승.
4. **스트레스 가중 ruin-and-recreate:** 가장 빡빡한 제약에 많이 연루된 점만 확률적으로 제거·재삽입!
5. **신뢰영역 SLP + 무손실 제약 축소** → **고정밀 활성 연립방정식 풀이** → **유리수 엄밀 검증!**
- **격자 미세화(Self-convolution) 특이 함정 (`teorth/optimizationproblems` `1b.md` `[Son2026c]`/`[Bal2026b]` `[V]`):**
  - `2×`/`4×` 균등 분할 시 짝수 시프트 영공간(nullspace)에 갇힘 → **엇갈린(staggered) 블록 평균 고정 갱신** + **비단조 Barzilai–Borwein/Armijo L-BFGS** + `XI-R` 비대칭 분할로 탈출!

## 4. 탐색 병리(Search Pathology) 진단 (`arXiv:2612.05687` `[V]`)
Provenance hypergraph(노드=해, 방향 하이퍼간선=참조한 선행 해→신규 해)에서 2대 병리를 계량 탐지:
- **RR (Redundant Rediscovery, 중복 재발견):** 탐색 실패 → **조상 요약 메모리(ancestor-summary memory)** 삽입으로 최소 겹침 문제에서 **28% 적은 해로 동일 점수 도달**!
- **PGNS (Poorly Grounded Next Steps, 근거 빈약 다음 단계):** 활용 실패 → 거부된 시도의 실패 이유를 압축해 프롬프트에 주입.

## 5. Fake-Moat 경고 (`swarm_01` `glm-adv-primal`)
평가 비용이 µs~ms인데 LLM 호출이 수 초 걸리는 소수점 끝자리 연마(`C1a`, `C1b` 12~16번째 자리)는 **LLM 세금**이다. 이런 문제는 LLM으로 **알고리즘/패밀리/탈출 규칙**만 짜고 내부 루프는 **zero-unsafe Rust**로 돌린다!
