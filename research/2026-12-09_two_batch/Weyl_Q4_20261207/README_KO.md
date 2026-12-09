# Weyl Multi-Hadamard 독립 연구 묶음 · 2026-12-07

`REPORT_KO.md`가 한국어 종합 보고서다. 전체 증명, 실행 코드, 입력·결과 원자료,
검산 기록, 실제로 확인된 Lean 파일과 미형식화 후보를 함께 담았다.

## 네 비트의 미지 지지

두 배치 최악 질의 수는 **80–82회**다. 지정한 70칸 회귀 마스크의 네 지지 응답에서는 84회, 마스크 전체의 최악은 186회다. 총 80회를 달성하려면 첫 배치는 60, 61, 65, 68, 69, 72칸 중 하나여야 한다. [새 보고서와 사용법](dec7/DEC7_KO.md) · [전역 증명](dec7/theory/INCIDENCE_KO.md)

```sh
python dec7/replay.py
python dec7/code/board_cli.py dec7/results/board70.json --cap 11
```

12월 5일 증명과 대조군은 [네 비트 보고서](q4/Q4_KO.md)에 수록했다. 그 회차의 CPU 계산은 `python q4/replay.py`로 재현한다.

## 가장 희소한 경우의 배치별 정확값

[새 한국어 보고서](endpoint/theory/ENDPOINT_KO.md)와 통합 보고서 §4.7에 \(q=k=3\)의 56·32·28회 증명 및 일반 차원 정리가 있다.

| 파일 | 내용 |
|---|---|
| [두 배치 하한](endpoint/theory/LOWER32_PROOF.md) | 최소 점유 그래프 정규화, 방향별 제약, 유한 탐색 완전성 |
| [하한 검산 기록](endpoint/results/endpoint_lower32.json) | 17종, 88개 유형, 31회 해 0개, 32회 양성 대조 |
| [세 배치 구성](endpoint/theory/THREE_ROUND_28.md) | 세 열 × 여섯 행으로 시작하는 28회 부호 복원 |
| [모든 차원의 두 배치 추가 비용](endpoint/theory/GENERAL_STRICT_GAP.md) | 작은 차원의 정수 계수와 큰 차원의 Fourier 안정성 증명 |
| [잉여류를 이용한 배치 구성](endpoint/theory/PAIRED_COSETS.md) | 무제한 적응형 최적값을 달성하는 일반 유한 배치 상한 |
| [부호를 제외한 지지 식별](endpoint/theory/UNSIGNED_FIRST.md) | 세 선에서 28점 한 배치의 완전 분류 |
| [독립 Python 검증기](endpoint/code/audit_profiles.py) | 제약 재생성, 비트셋으로 미충족 제약 검사 |
| [재실행 결과](endpoint/results/REPLAY.json) | 배포 결과와 재계산 결과의 일치 검사 |

전체 후속 검산에는 Python 3.10 이상과 C++17 컴파일러가 필요하다. 배포 루트에서 아래 명령을 실행한다. 두 번째 명령은 Python만으로 31회 하한을 독립 재검사한다.

```sh
python3 endpoint/code/replay_endpoint.py
python3 endpoint/code/replay_endpoint.py --independent-only
```

frame_validation.json의 three 행은 비교를 위한 29회 구성이다. 최적 28회 구성의 전체 서명과 응답 분포는 [three_round_28.json](endpoint/results/three_round_28.json)에 있다. [optimal_strips.json](endpoint/results/optimal_strips.json)은 16개 한 배치 설계 각각의 모든 부호 차트를 검사한다.

## 12월 5일 후속 연구

| 읽을 곳 | 포함 내용 |
|---|---|
| [한국어 통합 보고서](REPORT_KO.md) | §4.3–4.6에 추가 증명과 배치별 정확한 값 |
| [새 정리만 읽기](followup/theory/QUERY_UPDATE_KO.md) | 알려진 지지, 미지 지지, 부분 Hadamard 층 |
| [미지 지지의 점근 정밀화](followup/theory/FIXED_ASYMPTOTICS.md) | 고정 설계의 선도계수와 가산항, 두 배치 비교 |
| [두 배치 유한 증명서](followup/results/two_batches_small.json) | 9회 불가능 증명서와 10회 상한의 실제 주소표. 주소 \(4u+x\), 보정된 부호 기준 |
| [Lean 후속 명세](followup/theory/LEAN_CANDIDATES_KO.md) | 12월 5일 정리에 대한 명제·의존관계 |
| [재실행 결과](followup/results/REPLAY.json) | 새 실험 6개의 JSON 일치 검사 |

압축을 푼 폴더에서 Python 3.10 이상으로 실행한다. 외부 패키지나 통신은 필요하지 않다.

```sh
python3 code/verify_bundle.py
python3 followup/code/replay.py
```

기존 12월 3일 CPU 실험의 재실행 기록은 [BASELINE_CPU_REPLAY.json](followup/results/BASELINE_CPU_REPLAY.json)에 있다. 기존 Lean 로그는 당시의 검증 기록이며 이번 추가 정리는 위 명세에 수록했다.

## 가장 중요한 결과

- 이차 경로의 \(0,\pm2^{h-r/2}\) 법칙은 엄밀히 성립하며 기존 Walsh 정리의 적용이다.
- 실제 관측에서는 \(E|_{\ker B}\)가 단사이고 \(k=h-r\le q\)이다. 전체 지지는
  차원 \(2q-k\)의 affine 공간이고 모든 행·열에서 \(2^{q-k}\)개 성분이 살아 있다.
- 알려진 오른쪽 앵커가 있는 단일 H의 정확 최적값은 적응형 \(q+D_t(q)\),
  사전 지정 \(2(q+D_t(q-1))\)이다. 모든 \(t\ge1\)에 성립한다.
- 알려진 전체 H 층의 미지 경계는 적응형 \(2^q+q\), 사전 지정 \(2^q(q+1)\)이
  정확한 최적값이다. 아핀 위상만으로 지수적 하한이 생긴다.
- 국소 seam 게이지는 일반 다중 경계의 전체 fiber를 생성하지 못한다.
- 실제 실행은 모든 경로 변수를 소거한 compact chart descriptor를 사용한다.
- cubic 반례와 #P-hardness 경계, 작은 변수 집합의 조건부 분기를 구분했다.

원문의 source snapshot은 커밋 `3a70a2664be0eec55f54f56d4d2da666494e38d0`에
고정했다. 원격 저장소에는 쓰기 작업을 하지 않았다.

## 파일 안내

| 파일/폴더 | 내용 |
|---|---|
| `REPORT_KO.md` | 결론, 핵심 증명, 정확 질의표, 계산 결과, 남은 문제 |
| `theory/QUADRATIC_PATH_THEORY.md` | 경로 컴파일, Gauss 합, 실제 지지, 소거법, 일반 복원 상한 |
| `theory/OBSERVABILITY_QUERY_GAUGE.md` | 적응형·사전 지정 최적성, 알려진 지지의 최적 복원, 완전 게이지 교집합 |
| `theory/HIGHER_DEGREE.md` | cubic 반례, 직접 #SAT 환원, 구조적 정확 실행 |
| `theory/PRIOR_ART_AND_CLAIM_STATUS.md` | 선행 이론과 이번 정리의 구별, 출처, 검증 한계 |
| `theory/INDEPENDENT_AUDIT.md` | 독립 수학 감사 및 chirp·oracle·적응성 확인 |
| `theory/LEAN_PLAN.md` | 형식화된 범위와 나머지 정리 후보·의존성 |
| `code/` | Python 표준 라이브러리만 사용하는 실행·복원·검산 코드 |
| `results/` | seed, 입력 회로, 원자료, 정확 결과, 통합 검증 기록 |
| `lean/` | 29개 kernel-checked 정리, 재검증 스크립트, axiom 결과 |
| `source/` | 원문 스냅샷 및 commit·checksum provenance |
| `SHA256SUMS` | 배포 파일 무결성 확인값 |

## 실행

Python 3.10 이상을 권장하며 실제 검산은 Python 3.12.16에서 실행했다.
필요한 외부 Python 패키지는 없다. 압축을 푼 폴더에서:

```bash
python3 code/verify_bundle.py
python3 code/verify_bundle.py --replay
```

첫 명령은 배포 파일과 frozen source hash를 확인한다. 두 번째는 임시 복사본에서
모든 CPU 검산을 다시 실행하므로 동봉한 원자료를 덮어쓰지 않는다.

Lean까지 재실행하려면 실제 Lean 실행 파일을 지정한다.

```bash
python3 code/verify_bundle.py --replay --lean /path/to/lean
```

동봉 파일은 **Lean 4.36.0**에서 확인했다. 원문 고정 버전인 4.35.0에서의 실행은
하지 않았다. 설치나 다운로드를 자동으로 수행하지 않는다.

개별 실험을 직접 실행할 수도 있다. 이 경우 해당 frozen 결과 파일이 새 실행의
기록으로 바뀌므로 원래 `SHA256SUMS`와 다르게 되는 것이 정상이다.

```bash
python3 code/run_exact.py
python3 code/query_recovery.py
python3 code/nonadaptive_queries.py
python3 code/known_support_optimal.py
python3 code/gauge_intersection.py
python3 code/gauge_geometry_checks.py
```

## 실행 API 예

```python
from weyl_exact import Gate, compile_circuit

# code/ 디렉터리에서 실행. Gate 목록은 실제 적용 순서다.
gates = [Gate.H(0), Gate.U(0, {3}), Gate.H(1)]
circuit = compile_circuit(2, gates)
descriptor = circuit.descriptor()
print(descriptor.chart(u=0, x=0))
print(descriptor.as_dict())
```

위상 ANF에서 정수 mask의 켜진 비트가 단항식의 변수다. 예를 들어 mask 3은
\(x_0x_1\), mask 0은 상수 1이다. Hadamard는 원문과 같은 비정규화 Z+X이다.
`descriptor`는 입력 x의 q비트 뒤에 주파수 u의 q비트를 배치한다.

## 확인한 범위

새 seed의 120개 재검산을 포함한 220개 이차 회로, 38,953개 차트 성분,
22,128개 사전 지정 복원 사례, 1,430개 알려진 지지의 최적 복원 사례 등을
정확 산술로 검사했다. 사용자의 원래 120개 입력은 제공되지 않았으므로 동일
데이터의 재실행이라고 주장하지 않는다.

수학 정리는 문서에서 증명했다. Lean의 29개 정리는 그중 핵심 대수 부분이다.
전체 circuit·gauge·query chain까지 형식화했다고 주장하지 않는다.

일반적인 고정 다중 혼합 구조와 반복 라이브러리의 최적 질의 수는 완전히
해결되지 않았다. 알려진 H 층의 여러 범위와 알려진 지지의 real Clifford
클래스에서는 정확한 최적값을 얻었다. 각 정리의 범위는 보고서와 원문 증명에
명시되어 있다.
