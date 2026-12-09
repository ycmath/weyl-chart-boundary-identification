# 네 비트 검산 재실행

**12월 7일 갱신.** 아래는 12월 5일 기록이다. 현재 전역 범위 80–82와 판정기는 [후속 보고서](../dec7/DEC7_KO.md)에 있다.

[한국어 보고서](Q4_KO.md)에 모형, 증명, 결과표와 다음 탐색 범위가 있다. 배포 루트에서 다음과 같이 실행한다.

```sh
python3 q4/replay.py
```

Python 3.10 이상, NumPy, g++ 및 C++20을 사용한다. 컴파일된 실행 파일과 재생성한 TSV는 임시 디렉터리에 둔다. 결과가 배포 파일과 다르면 실패한다. 수학 증명과 검사기를 함께 보아야 유한 계산이 어떤 설계들을 배제했는지 판단할 수 있다. 정수 증명서 자체는 Python 표준 라이브러리로 재생한다.

```sh
python3 q4/global/verify_lower74.py
python3 q4/global/audit_integer.py
python3 q4/global/size81_check.py
python3 q4/code/erasure_audit.py
```

## 새 첫 배치 시험

- 초평면 필터에 넣는 JSON은 중복 없는 주소 목록이다. 각 주소는 0–15의 정수 두 개로 쓴다. 예를 들어 `[[0,1],[2,3]]`은 입력 0, 출력 1과 입력 2, 출력 3이다. `python3 q4/five_columns/hyperplane_filter.py board.json`은 151,200개의 초평면·선형부 조합에서 얻은 하한 및 증인을 반환한다.
- 한 첫 응답에 맞는 둘째 배치를 확인할 때는 `python3 q4/code/check_completion.py check.json`을 쓴다. 키는 `first`, `second`, `target_map`이다. 처음 두 값은 주소 목록이고 마지막은 입력 0–15 순서의 기준 지도 출력 16개다. 지도와 같은 첫 적중 주소를 주는 모든 아핀 전단사를 열거한다. 사용자가 후보를 직접 지정하려면 `target_map` 대신 `maps`에 지도 목록을 넣는다.
- `python3 q4/code/solve_fiber.py solve.json`은 `first`, `target_map`, `budget`을 받는다. `budget`은 둘째 배치에 쓸 수 있는 셀 수다. 가중 기저 상·하한으로 즉시 결정되지 않으면 아직 끊지 못한 최소 종속 집합에서 분기한다. 가능하면 실제 `second` 주소 목록을, 불가능하면 `feasible: false`를 반환한다. 이 판정은 공급한 첫 응답에 대한 것이다. 한 설계의 최악 비용을 확인하려면 서로 다른 모든 첫 응답을 덮어야 한다.
- 파일을 넘기지 않으면 각 도구가 배포된 대조 예제를 수행한다. 계산 발견에만 쓰는 선택 프로그램 `global/find_separators.py`에는 SciPy가 필요하다.

## 재현 범위

기존 묶음의 실행 코드와 12월 3일 고정 원문을 함께 수록했다. 이전 결과의 재현 기록은 기존 각 results 디렉터리에 있다. 이번 실행 결과는 [REPLAY.json](results/REPLAY.json)에 있다. [Lean 후보](lean/CANDIDATES_KO.md)는 이번 수학적 명제와 정수 검증의 선후 관계를 정리한다.
