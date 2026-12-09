# 독립 적대적 감사: 관측·질의·게이지 정리

**2026-12-05 update.** This dated baseline note records the 3 December results. See the [updated theorems](../followup/theory/QUERY_UPDATE_KO.md) for the known-support fixed optimum, unknown-support batch results, and the all-degree solution for a prescribed partial Hadamard layer. The [formalization plan](../followup/theory/LEAN_CANDIDATES_KO.md) covers the additional statements.

이 감사는 핵심 수학 유도와 Lean 보조정리 담당자가 별도로 수행했다.
`code/query_recovery.py`와 `code/gauge_geometry_checks.py`를 읽고, 제시된 정리의
가정·정규화·정보 하한을 재검토했다. 검산 수치를 증명으로 대체하지 않았다.

## A. 판정

| 주장 | 판정 | 반드시 유지할 조건 |
| --- | --- | --- |
| 알려진 right anchor, single Hadamard, \(t\ge1\): 정확히 \(q+D_t(q)\) | 증명 타당 | 원문과 같은 signed scalar oracle, 적응적 질의 |
| 전 Hadamard anchor \(U_{a,P}\widetilde H^{\otimes q}\), \(t\ge1\): 정확히 \(2^q+q\) | 증명 타당 | 한 질의는 정확한 signed scalar, 결정론적 적응적 최악값 |
| 부분 Hadamard \(m\)개와 affine phase: 정확히 \(2^m+2q-m\) | 증명 타당 | support label과 전역 부호도 미지, 같은 oracle 모델 |
| 알려진 global support, 모든 signed real Clifford의 부호: \(D_2(2q-k)-1\) if \(q-k\ge1\) | 증명 타당 | chirp 제거, 적응적 질의, Hadamard 수/회로 구조를 별도로 제한하지 않은 클래스 |
| 위에서 \(q-k=0\): \(D_2(q)\) | 증명 타당 | 전역 부호 포함 |
| 두 factor의 정확한 gauge는 군 교집합 | 증명 타당 | 관측 대상은 특정 factor가 아니라 곱 연산자임을 구분 |
| 각 seam의 local gauge만으로 긴 factorization fiber 전체가 생성됨 | 일반적으로 거짓 | 두 Hadamard의 명시적 비국소 반례 존재 |

## A.1. 신규 single-Hadamard 정리의 추가 감사

mixed bit를 \(s\), 나머지 \(q-1\)개 bit를 \(z\)라 쓰면 유일하게

\[
 P(s,z)=R(z)+sD(z),\quad
 R\in\mathrm{RM}(t,q-1),\quad
 D\in\mathrm{RM}(t-1,q-1).
\]

\(W=U_{a,P}\widetilde H_r\)의 정확한 chart는

\[
 K_W(u,(x_r,z))
 =2(-1)^{u\cdot a+u_rx_r+R(z)}
    \mathbf1_{u_r=x_r+D(z)}.
\]

**상한.** \(u=0,x_r=0\)에서 \(|z|\le t-1\)인 입력을 질의하면 zero 여부가
\(D(z)\)를 직접 준다. 이 \(D_{t-1}(q-1)\)개 평가로 \(D\)를 복원한다.
다음 \(u=0,x_r=D(z)\), \(|z|\le t\)인 occupied 입력의 부호로 \(R\)를 복원한다.
비용은 \(D_t(q-1)\)개다. \(z=0\)의 기준 부호에서 \(u=e_j\)로 바꾸고
\(x_r=D(0)+\mathbf1_{j=r}\)로 support를 유지하면 한 번씩으로 \(a_j\)를 얻는다.
따라서 합계는

\[
 D_{t-1}(q-1)+D_t(q-1)+q=q+D_t(q).
\]

**하한.** 미지의 계수를 \(D\) 부분과 \(\theta=(a,R)\) 부분으로 나눈다. 각 질의의
support 조건은 \(D\) 계수의 affine equation 하나이며, occupied sign은 \(\theta\)
계수의 affine equation 하나다. 특히 sign 식의 \(u_rx_r\)는 이미 선택한 질의의
알려진 상수이고, \(D\)와 \(\theta\)의 곱은 없다.

적대자는 두 affine 후보 공간의 직접곱 \(A_D\times A_\theta\)를 유지한다.
support evaluation이 \(A_D\)에서 아직 미정이면 zero로 답하고 그 공간의 차원을
정확히 1 줄인다. 이미 off-support로 확정되면 zero로 답하되 차원을 줄이지 않는다.
이미 occupied로 확정되면 가능한 부호 하나를 답해 \(A_\theta\)의 차원을 최대 1만
줄인다. 그러므로 어떤 질의도 유지되는 후보 공간의 총 차원을 1보다 많이 줄이지
못한다. 초기 차원은 \(q+D_t(q)\)이고 서로 다른 매개변수는 서로 다른 연산자를
만들므로, 유일 복원에는 적어도 그만큼의 질의가 필요하다.

이 하한은 일반 ternary decision-tree의 \(\log_3\) 하한보다 강하다. response가
0 또는 \(\pm2\)라는 사실만 세는 대신, zero가 지우는 support 비트와 비영 부호가
지우는 phase 비트를 분리하여 직접곱 구조를 보존하기 때문이다.

known right factor \(U_2=U_{a_2,P_2}\)가 있는 원문의 sandwich는 (2.5)를 이용해
\(x=y+a_2\)로 질의를 바꾸고 알려진 부호를 곱하면 된다. 이는 한 scalar 질의를
정확히 한 scalar 질의로 옮기므로 count는 변하지 않는다.

원문 Theorem 4.3은 predetermined doublet 상한
\(2(D_t(q)+q-1)\)을 제시했다. 이번 정리는 **적응적** scalar oracle에서 최적값을
\(q+D_t(q)\)로 정한다. 원문이 그 doublet 수를 최적이라고 주장한 것으로
서술해서는 안 된다. \(t=1\)이면 \(2q+1\)이며 부분 Hadamard affine 정리와 일치한다.

## B. 전 Hadamard anchor의 상한과 하한

\(W=U_{a,P}\widetilde H^{\otimes q}\)라 두고
\(\widehat p(\lambda)=\sum_z(-1)^{P(z)+\lambda\cdot z}\)라 쓰면

\[
 K_W(u,x)=(-1)^{u\cdot(a+x)}\widehat p(u+x).
\]

따라서 \(u=0\)의 \(2^q\)개 입력 질의로 전체 Walsh spectrum을 얻고 inverse Walsh로
\(P\)를 복원한다. spectrum은 영함수가 아니므로 비영 \(\lambda\)를 고른다.
각 \(j\)에 대해 \((u,x)=(e_j,\lambda+e_j)\)를 한 번 질의하면 알려진
\(\widehat p(\lambda)\) 및 \(e_j\cdot x\)를 제거하여 \(a_j\)를 얻는다.
총 \(2^q+q\)개이며 phase 차수에 제한이 없다.

최적성에는 affine 부분족 \(P(z)=b\cdot z+c\)만으로 충분하다. 이때
\(\widehat p\)는 미지의 \(b\)에서만 비영이고, 모든 질의는 \(u+x=b\)인 후보 한 개를
검사한다. 첫 비영값 이전의 zero 응답은 \(a,c\)에 아무 정보도 주지 않는다.
적대자는 \(2^q-1\)개의 서로 다른 후보를 차례로 배제하게 할 수 있다. 마지막 후보가
확정된 뒤에도 \(q+1\)개의 자유 부호 비트가 남고, 각 비영 scalar는 1비트만 준다.
따라서 최악 깊이는 \((2^q-1)+(q+1)=2^q+q\) 이상이다.

이 하한은 \(t\ge1\)인 모든 phase 클래스에 적용된다. \(t=0\) 또는 shift가 미리 알려진
클래스에 그대로 적용한다고 주장하지 않는다.

## C. 부분 Hadamard affine 클래스

\(S\)는 \(m\)개의 mixed wire 집합, \(T\)는 나머지 wire 집합이다. affine phase
\(P(z)=b\cdot z+c\)에 대해서

\[
 K_W(u,x)=2^m\mathbf1_{u_S+x_S=b_S}
 (-1)^{c+b_T\cdot x_T+u\cdot a+u_S\cdot x_S}.
\]

support의 위치를 찾는 최악 비용은 \(2^m-1\)개의 zero 응답이다. support가 결정된
뒤의 독립 부호 비트는 \(a\), \(b_T\), \(c\), 즉 \(2q-m+1\)개다. 따라서 하한은
\(2^m+2q-m\)이다. 구현은 origin에서 support 후보를 탐색하고, 그 비영 부호를 기준으로
\(q\)개의 shift bit와 \(q-m\)개의 unmixed phase bit를 읽어 이 하한을 달성한다.

\(m=0\)이면 \(2q+1\), \(m=q\)이면 \(2^q+q\)가 되어 양 끝점도 맞는다.
검산의 작은 결정트리 최적화는 이 일반 하한의 대체물이 아니라 독립 검증이다.

## D. 알려진 support의 부호 복원

### D.1. chirp 조건은 필수

원문의 chart는 \(K_W(u,x)=(-1)^{u\cdot x}(FW)_{u,x}\)이며 여기서 \(F\)는
비정규화 Walsh 행렬이다. 따라서 유니터리 조건을 검사할 때는 **알려진 chirp를
제거한 kernel의 부호 위상**을 써야 한다. 반례는 이미 \(q=1,W=I\)에서 나온다.
\(K_I\equiv1\)이므로 직접 chart 위상의 mixed coefficient는 0이지만 \(I\)는
유니터리다. chirp를 더한 위상은 \(ux\)이고 mixed coefficient가 1이다.

따라서 canonical support에서 \(C\)가 가역이라는 문장은 dechirped phase를 뜻한다.
직접 \(K\)의 위상을 쓴다면 조건은 \(C+J\)가 가역인 것으로 바뀐다. \(J\)는 known
coordinate changes를 거친 \(u\cdot x\)의 mixed block이다. 이 보정은 알려진 한
비트를 각 응답에 xor하는 것이므로 query count를 바꾸지 않는다.

### D.2. canonical support와 실현 가능성

codimension \(k\) support의 양쪽 사영이 전사이므로, 독립적인 알려진 affine
입출력 좌표변환 후 support를 \(u_1=x_1\)로 둘 수 있다. \(x_1\)은 \(k\)비트,
\(x_2,u_2\)는 각각 \(m=q-k\)비트다. support의 차원은 \(d=k+2m=2q-k\)다.
dechirped quadratic phase를

\[
 R=f(x_1,x_2)+g(u_2)+x_1^TAu_2+x_2^TCu_2
\]

로 쓴다. 상수항 중복 없이 모든 \(d\)변수 quadratic ANF를 표현한다.
고정된 \(x_1\) block 안에서 두 입력열의 내적은

\[
 \sum_{u_2}(-1)^{(x_2+x'_2)^TCu_2}
\]

의 상수 부호배다. 이것이 서로 다른 모든 \(x_2,x'_2\)에서 0이 되는 조건은 정확히
\(C\)의 가역성이다. 서로 다른 \(x_1\) block들은 support가 분리되어 자동 직교한다.
그 조건 아래 모든 이러한 kernel은 affine permutations, Hadamards, quadratic
diagonal phases로 구현되므로 실수 Clifford 클래스 안에 있다.

### D.3. 계수 수와 binary 하한

\(D=D_2(d)=1+d+\binom d2\)라 하면 \(m^2\)개의 mixed block 계수 외에는 모두
자유롭다. 따라서 admissible 부호 패턴 수는

\[
 2^{D-m^2}|\mathrm{GL}(m,2)|
 =2^D\prod_{j=1}^m(1-2^{-j}).
\]

\(m\ge1\)이면 이 곱은 \(1/4\)보다 크고 \(1/2\) 이하이므로 그 로그의 올림은
정확히 \(D-1\)이다. support가 알려져 있으므로 support 밖의 질의는 항상 0이고,
support 안의 응답은 알려진 크기에 부호 1비트만 가진다. 이로부터 \(D-1\) 하한이
성립한다. \(m=0\)이면 모든 \(D_2(q)\) 계수가 자유로워 하한은 \(D_2(q)\)다.

### D.4. 상한의 적응성

표준 low-weight quadratic interpolation으로 \(C\)의 마지막 행을 제외한 계수를
읽는다. 비용은 \(D-m\)이며, 앞의 \(m-1\)개 행도 이 과정에서 복원된다. 이 행들은
독립이다. 그 공통 오른쪽 kernel의 유일한 비영 벡터 \(n\)을 계산하면 가역성 때문에
마지막 행 \(c\)는 \(c\cdot n=1\)을 만족한다. \(n\)에서 1인 좌표 하나를 골라
그 좌표 외 \(m-1\)개의 계수를 질의하고 마지막 계수를 계산한다. 합계는 \(D-1\)다.

**생략할 좌표를 앞선 응답으로 결정하므로 이 상한은 적응적이다.** 고정된
비적응적 질의 집합도 같은 개수로 충분하다는 추가 주장은 이번 결과에 포함하지 않는다.
또한 이 count는 모든 real Clifford를 허용하는 클래스의 것이다. 고정된 Hadamard 수,
특정 gate library, 반복 label, 특별한 회로 architecture로 제한하면 후보 집합이
줄어들 수 있으므로 동일한 하한을 자동으로 옮기지 않는다.

## E. gauge 감사

알려진 가역 \(C\)와 group \(G\)에서
\(A C B=A' C B'\)이면 \(g=B'B^{-1}\)는
\(G\cap C^{-1}GC\)에 속하고

\[
 B'=gB,\qquad A'=A C g^{-1}C^{-1}.
\]

역도 직접 대입으로 성립하고 \(g\)는 유일하다. 따라서 two-factor fiber는 해당
교집합군의 torsor다. 이 일반 군론은 phase 차수나 Hadamard 수를 가정하지 않는다.

quadratic gate 군 \(G_2\)와 **실수 Clifford** \(C\)에 대해서는 signed real Pauli
kernel의 크기 \(2^{2q+1}\)를 분리하고, quotient의 alternating shear 공간과 그
conjugate 공간의 교집합 차원을 \(d_C\)라 두어
\(|G_2\cap C^{-1}G_2C|=2^{2q+1+d_C}\)를 얻는다. 이차 shear는 \(I+N_B\) 꼴이므로
conjugation 후 다시 shear가 되는 조건은 \(B\)에 대한 GF(2) 선형 방정식이다.
임의의 복소 Clifford까지 허용하면 signed real Pauli kernel 보존을 다시 검사해야
하므로, 이번 식은 실제 H·CZ·real translation 회로 문맥에서 사용한다.

여러 seam의 국소 gauge는 각 중간 factor에 왼쪽과 오른쪽에서 작용하므로 해당
seam들의 작용은 서로 교환한다. 그러나 전체 fiber를 항상 생성하지는 않는다.
\(q=2\), 두 \(H_0\), \(J=\mathrm{CZ}\)에 대해

\[
 I\widetilde H_0 I\widetilde H_0 I
 =2I
 =J\widetilde H_0 I\widetilde H_0 J,
\]

이지만 \(H_0JH_0\)는 translation family 밖의 CNOT이므로 \(J\)는 한 seam의
허용 교집합에 속하지 않는다. 바깥 factor의 \(J\)를 국소 gauge들의 곱으로 만들 수
없다. 긴 factorization의 gauge completeness를 두 factor 정리에서 자동 추론하지 않는다.

## F. 관측 모델의 한계

이 ZIP의 질의 하나는 **원문의 정확한 signed chart scalar 한 개**다. 물리적
양자 측정 한 번, unitary black-box 호출 한 번, Bell sample 한 개와 동일하지 않다.
원문 oracle는 전역 부호도 보존한다. 기준 위상과 간섭하는 추가 접근이 없는 일반
물리적 실험은 \(U\)와 \(-U\)를 구별하지 않으므로, 전역 부호를 포함한 최적성을
실험 shot 수의 최적성으로 옮기면 안 된다.

또한 전체 chart는 선형 역변환으로 연산자를 정하지만 gate factorization을 유일하게
정하지는 않는다. anchor, 추가 word 또는 gauge quotient의 선택은 식별 대상의
명세에 속한다. 많은 scalar를 더 읽는 것만으로 완전한 operator gauge를 해소할 수 없다.

## G. 최종 추가 감사: 비적응적 질의 QN0–QN3

`OBSERVABILITY_QUERY_GAUGE.md` §4A와 `code/nonadaptive_queries.py`를 별도로 읽었다.
네 정리의 하한과 대응 사전 결정 probe set은 모두 타당하다.

| 정리 | 정확한 비적응적 최적값 | 하한의 핵심 |
| --- | --- | --- |
| QN0, single H, \(t\ge1\) | \(2(q+D_t(q-1))\) | \(D\equiv0\)와 \(D\equiv1\)의 disjoint support 각각에 \(q+D_t(q-1)\) 부호 비트 필요 |
| QN1, full H, \(t\ge1\) | \(2^q(q+1)\) | 각 hidden offset \(b\)의 disjoint support마다 \(q+1\) 비트 필요 |
| QN2, partial H, affine phase | \(2^m(2q-m+1)\) | 각 \(b_S\) support마다 \(2q-m+1\) 독립 affine 부호 비트 필요 |
| QN3, partial H, \(t\ge\max(1,q-m)\) | \(2^q+q2^m\) | \(P(s,z)=b\cdot s+c(z)\), constant \(b\), arbitrary \(c\) 부분족 |

QN0은 원문의 known-right-anchor 모델에 그대로 적용된다. anchor 제거에 필요한
입력주소 변경과 알려진 부호 곱은 응답을 보기 전에 정해지므로 비적응성을 보존한다.
첫 doublet 집합은 \(D(z)\)와 \(S(z)=R(z)+a_rD(z)\)를 주고, \(x_r=1,z=0\)에서의
추가 doublet는 \(a_r\)를 준다. \(S,D\)의 차수가 \(t\) 이하이므로
\(q-1\)변수 low-weight ball 사용이 맞다. 원문보다 줄어든 수는 정확히
\(2(D_{t-1}(q-1)-1)\)이며 \(t=1\)에서는 원문의 predetermined \(4q\)가 최적이다.

QN3의 degree threshold가 적응적 포화 정리보다 하나 이른 것은 오류가 아니다.
비적응적 하한에는 mixed slope \(b\)가 **상수**인 부분족만 필요하므로 차수는
\(\max(1,q-m)\)이다. 적응적 포화 하한의 공간별 hidden slope \(b(z)\)는
\(b(z)\cdot s\) 때문에 차수 \(q-m+1\)까지 필요하다. 두 하한이 사용하는
부분족이 다르며, 비적응적 threshold를 적응적 정리로 옮기지 않는다.

코드의 모든 protocol은 전체 `plan`을 구성한 뒤 `read_fixed`를 호출한다.
`read_fixed`는 예상 질의 개수와 중복 부재를 확인한 다음에만 oracle를 평가한다.
비영 spectral index 및 occupied doublet member의 선택은 이미 저장된 응답 안에서만
수행되며 추가 질의 좌표를 결정하지 않는다. 따라서 명세상 비적응적 질의 구현이 맞다.
이 마지막 감사에서는 추가 실험을 실행하지 않고 기존 코드·증명 범위를 확인했다.
