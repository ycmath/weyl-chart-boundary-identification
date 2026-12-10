# 원본 연구 ZIP 보관

각 파일은 당시 제공한 원본 바이트를 보존한다. 현재 경계와 당시 경계가 다를 수 있으므로 [최신 상태](../research/STATE.md)를 먼저 확인한다. 전체 SHA-256과 크기는 [ORIGINALS.json](ORIGINALS.json), 명령행 검사는 [SHA256SUMS](SHA256SUMS)에 있다.

| 원본 | 내용 |
|---|---|
| [Weyl_Query_Update_20261205.zip](originals/Weyl_Query_Update_20261205.zip) | 알려진 지지의 고정·적응 질의 후속 |
| [Weyl_Endpoint_20261205.zip](originals/Weyl_Endpoint_20261205.zip) | 희소 종단 그래프와 한·두 배치 연구 |
| [Weyl_Q4_20261205.zip](originals/Weyl_Q4_20261205.zip) | 네 비트 이차 보간 및 초기 두 배치 공략 |
| [Weyl_Q4_20261207.zip](originals/Weyl_Q4_20261207.zip) | 두 배치 하한·필터의 중간 통합 |
| [Weyl_Q4_20261209.zip](originals/Weyl_Q4_20261209.zip) | 두 배치 최적값 82회와 앞선 자료 통합 |
| [Weyl_ThreeBatch_20261209.zip](originals/Weyl_ThreeBatch_20261209.zip) | 세 배치 72회, 첫 마스크 추가 비용 하한 |
| [Weyl_JointFinal_20261209.zip](originals/Weyl_JointFinal_20261209.zip) | 첫 48·50칸의 공동 마지막 복원 하한과 첫 46칸 부분 구성 |
| [Weyl_First46_20261209.zip](originals/Weyl_First46_20261209.zip) | 첫 46칸의 71회 불가능, 출력 초평면 덮개 필터, 세 지지 최종 하한 |
| [Weyl_PairTrap_20261209.zip](originals/Weyl_PairTrap_20261209.zip) | 쌍별11회·공동15회의 실제 관측 반례와 안전한 마지막 배치 필터 |

```sh
cd archives
sha256sum -c SHA256SUMS
```

실행용으로 풀어 둔 현재 묶음은 `research/`에 있다. 원본의 경로와 내부 체크섬은 그대로 보존했다. 오래된 보고서에 적힌 미해결 상태, 원격 변경 여부, 형식화 상태는 그 보고서를 만든 시점의 기록이다.
