# Weyl 차트 §6 · 2026-12-09

[이번 한국어 연구 보고서](WEYL_Q4_20261209_KO.md)에서 네 비트 미지 지지·이차 부호 차트의 결정적 두 배치 최적값 **82회**를 증명한다. [12월 3일 원고를 기준으로 한 기본 이론과 직전 보고서](Weyl_Q4_20261207/REPORT_KO.md)도 포함했다. 최상위의 결과가 최신이다.

## 재현

ZIP을 풀고 이 디렉터리에서 실행한다. Python 3.12, NumPy, SciPy 및 C++20 컴파일러가 필요하다. CPU의 이진·정수 산술로 검사한다. 전체 재생은 두 개의 크기별 작업을 병렬 실행하며 몇 분 걸릴 수 있다. `-O` 옵션으로 Python의 assert를 끄면 검증이 무효화된다.

```sh
python replay.py
python dec9_main/code/check_circuits.py
```

첫 명령은 앞선 전역 하한 축소, 82회 양성 대조, 저밀도 네 경우, 크기별 정수 부등식, 마지막 30가지, 기저 16칸 하한을 재생한다. 두 번째 명령은 이전 고정 시드의 회로 220개와 이차·고차 위상 검산을 다시 실행하고 저장된 회로별 결과를 대조한다. 한 경우만 재생하는 명령은 다음과 같다.

```sh
python dec9_main/code/verify_case.py 66 81
python dec9_strip_extra/finish66.py
python Weyl_Q4_20261207/dec7/code/board_cli.py --controls
```

최상위 [정수 검산 결과](RESULTS.json)와 [세부 원자료](dec9_main/results)에 실행 결과가 있다. 독립 증명은 [80회 감사](dec9_global/AUDIT80.md), [66+15](dec9_strip_extra/FINISH66_KO.md), [기저 밖 16칸](dec9_five/FIVE_KO.md)에서 확인할 수 있다. [Lean 후보의 가정과 범위](dec9_main/lean/CANDIDATES_KO.md)를 함께 수록했다. `SHA256SUMS`는 최상위 체크섬 파일 자신을 제외한 배포 파일을 기록한다.
