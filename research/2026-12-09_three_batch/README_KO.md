# Weyl q=k=4: 세 배치 72회와 첫 배치 하한

2026년 12월 9일 후속 연구. 정확한 성분 질의가 가능한 부호 있는 아핀 전단사 그래프를 다룬다. 원격 저장소를 변경하지 않은 독립 연구 묶음이다.

주 보고서는 `REPORT_KO.md`다. 핵심 결과는 세 배치 전역 범위 **71–72회**, 첫 56칸 고정 최적 **73회**, 첫 52칸 고정 최적 **72회**다. 두 고정 첫 배치의 하한은 이후 완전 적응형 질의에도 성립한다. 전역 71회의 존재는 열려 있다.

## 실행

Python 3.10 이상, NumPy, C++17 컴파일러가 필요하다. 검증의 수치 연산은 정수와 GF(2) 연산이다. 부동소수점 최적화기가 필요하지 않다. 검증의 `assert`를 유지해야 하므로 Python의 `-O` 옵션을 사용하지 않는다.

```sh
python replay.py
```

저장된 JSON 결과와 새 결과를 비교한다. 두 프로토콜의 모든 322,560개 지지, 실제 부호를 포함한 복원 사례, 첫 배치 하한, 조건부 배제 증명, 부분 구성의 회귀 예제를 다시 검사한다. C++ 첫 배치 필터는 임시 디렉터리에 컴파일하며, 출력 증인의 전체 후보를 별도 Python 구현으로 대조한다.

개별 실행:

```sh
python code/protocol72.py
python code/protocol.py
python code/opening_screen.py examples/first52.json
python code/verify_first48_middle.py
```

## 알고리즘 API

`code/protocol72.py`의 `recover(read_batch)`는 배치 질의 콜백을 세 번 호출하고 `(g, signs)`를 반환한다. `g[x]`는 출력, `signs[x]`는 해당 지지에서의 ±1 부호다. 콜백은 `[(input, output), ...]`를 받고 같은 순서의 `0, +1, -1` 답을 반환한다. 질의 계획은 이전 배치의 결과에만 의존한다. 실행 중 회로 경로를 열거하지 않는다.

```python
import sys
sys.path.insert(0, "code")
from protocol72 import recover

def read_batch(cells):
    return [signs[x] if g[x] == y else 0 for x, y in cells]

recovered_g, recovered_signs = recover(read_batch)
```

`g`는 16개 정수의 아핀 전단사 순열, `signs`는 차수 2 이하 Boolean 위상에서 나온 16개 ±1 값이어야 한다.

## 파일 지도

| 위치 | 내용 |
|---|---|
| `REPORT_KO.md` | 결론, 증명, 구현, 검산, 남은 71회 문제 |
| `theory/PROOF72_KO.md` | 첫 52칸의 전체 세 배치 72회 구성 |
| `theory/PROOF_KO.md` | 첫 56칸의 73회 구성과 사용자 회귀 예제 |
| `theory/OPENING_DEFECT_KO.md` | 첫 0 응답의 방향별 랭크와 고정 첫 배치 하한 |
| `theory/FIRST71_KO.md` | 최소 적중 차 집합 하한과 마지막 배치의 필요조건 |
| `theory/EXPLORATION_KO.md` | 첫 48칸에서 둘째까지 지지를 결정하는 설계의 조건부 배제 |
| `theory/PARTIAL46_KO.md` | 첫 46칸의 전부 0인 응답만을 71회로 끝내는 구성 |
| `theory/PROMISING_KO.md` | 첫 52칸의 한 칸 삭제 배제, 첫 50·46칸 빈 응답의 최적값 |
| `code/` | 실행 가능한 프로토콜, 독립 검증기, 필터 |
| `results/` | 정확 검산 결과 JSON |
| `examples/` | `[입력, 출력]` 주소 배열로 저장한 첫 배치 |
| `lean/` | 미컴파일 산술 후보와 핵심 형식화 설계 |
| `PROVENANCE.json` | 모형, 출처, 검산 범위, 형식화 상태 |
| `SHA256SUMS` | 배포 파일의 SHA-256 |

`first48_middle.json`, `first50_middle.json`의 배제는 둘째까지 지지를 확정하는 알고리즘에 한한다. `zero46_receipt.json`, `h1_plane48_receipt.json`, `promising_receipt.json`의 부분 구성은 각각 특정 첫 응답 가지에 적용된다. 이들 파일은 전역 71회 알고리즘이나 그 불가능 증명을 주장하지 않는다.
