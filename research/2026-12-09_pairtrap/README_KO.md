# 쌍별 11회, 공동 15회 — Weyl 마지막 배치 회귀

주어진 첫46·둘째12의 관측을 독립 재현했다. 후보는 정확히 세 개이며, 어느 쌍도 마지막 11회에 풀리지만 전체는 정확히 15회가 필요하다. 남은 13회 예산에서 실패한다.

- [보고서](REPORT_KO.md): 후보·최적 마스크·명시적 위상 충돌·현재 연구 경계.
- [일반 정확 비용 정리](theory/EXACT_EXTENSION_COST_KO.md): 같은 입력 초평면 제한을 가진 m개 확장의 비용 `mq+D₂(q−1)−r`.
- [검증기](code/last_batch.py): 같은 제한 묶음의 안전한 하한, 정확한 경우의 공통 마스크, 미판정 상태.
- [회귀](code/verify_regression.py): 쌍별 합격·전체 탈락, 총71개의 동일 관측을 내는 두 차트, 잘못된 합격 방지.
- [독립 감사](code/audit_pairtrap.py): 전체322,560 지지 생성과 18,432회 정확 위상 보간.
- [Lean 후보](theory/LEAN_CANDIDATES_KO.md): 형식화할 정리와 미실행 범위.

## 재생

```sh
python replay.py
```

Python 표준 라이브러리만 필요하다. `-O`를 사용하지 않는다. 저장된 JSON과 새 실행 결과를 정확히 대조한다.

## 검증기 사용

```python
from last_batch import screen_family, final_ranks

result = screen_family(candidate_graphs, known_nonzero_inputs, budget=13)
# decision: reject / accept / undetermined
# accept에는 모든 후보에서 랭크를 채우는 공통 마스크가 함께 있다.
```

각 지지는 아핀 전단사이고, 각 지지에 이전 관측과 양립하는 모든 이차 위상이 허용되는 정확 성분 질의 모형이다. 후보가 같은 출력 초평면을 가진다는 사실만으로 묶지 않는다. **입력 초평면에서의 함수 제한 자체가 같아야 한다.**

이 반례는 기존 첫46 전체 하한을 73회로 올리지 않는다. 지정된 첫 두 배치와 해당 응답 가지의 최적 총수가73이라는 뜻이다. 세 배치 전역 범위는71–72다. 이전 동결 ZIP은 보존하고 이 회귀를 별도 묶음으로 추가했다.
