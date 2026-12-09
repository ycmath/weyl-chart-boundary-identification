# Lean 형식화: 검증 완료 범위와 다음 후보

**2026-12-05 update.** This dated baseline note records the 3 December results. See the [updated theorems](../followup/theory/QUERY_UPDATE_KO.md) for the known-support fixed optimum, unknown-support batch results, and the all-degree solution for a prescribed partial Hadamard layer. The [formalization plan](../followup/theory/LEAN_CANDIDATES_KO.md) covers the additional statements.

검토 기준: 원문 `paper/paper.md`의 §2, §4, §6 및 §5의 기존 Lean 대조표.
이 문서는 이번 독립 연구의 형식화 범위를 기록한다. 원문 저장소를 수정하지
않았고, 원문이 보고한 82개 정리의 검증을 이번 29개 정리 검증과 합산하지 않는다.

## 1. 실제 검증 결과

`lean/MultiHadamardCore.lean`을 **Lean 4.36.0**에서 컴파일했고 exit code는 0이다.
29개 정리 모두 `#print axioms`로 확인했다. 15개는 공리 의존성이 없으며,
나머지는 `propext` 또는 `propext, Quot.sound`에만 의존한다.
`sorryAx`, `Classical.choice`, `Lean.ofReduceBool` 의존성은 없다.
사용자 정의 axiom 선언과 `native_decide`는 사용하지 않았다.

원문의 고정 버전은 `leanprover/lean4:v4.35.0`이다. 해당 버전은 실행하지 않았으므로
**4.35.0에서의 호환성은 검증 완료라고 쓰지 않는다.** Mathlib도 사용하지 않았다.
전체 로그는 `lean/axcheck.log`, 버전·소스 해시·정리별 공리 목록은
`lean/verification.json`에 있다. `lean/verify_lean.py`는 사용자에게 설치된 Lean의
경로를 인수로 받아 동일 검증을 수행한다.

### 핵심 정리 대조표

| Lean 선언 | 정확한 검증 내용 | 차원 범위 |
| --- | --- | --- |
| `sign_xor`, `sign_cancel_xor` | 이진 부호의 곱 법칙 및 공통 부호 소거 | 모든 Bool |
| `linear_elimination` | \(\sum_z(-1)^{c+az}=0\) 또는 \(2(-1)^c\) | 모든 계수 |
| `quadratic_pair_elimination` | \(\sum_{s,t}(-1)^{c+st+as+bt}=2(-1)^{c+ab}\) | 모든 계수 |
| `quadratic_pair_elimination_parametric` | 위 계수가 남은 변수의 함수인 경우에도 점별 항등식 | 임의 매개변수 타입 |
| `cubeSum_translate` | \(\sum_x f(x+v)=\sum_x f(x)\) | 모든 \(n\ge0\) |
| `cubeSum_swap`, `cubeSum_correlation` | 유한 Fubini 및 순환 상관 합 | 모든 \(n,m\ge0\) |
| `walsh_square_autocorrelation` | \(S_f^2=\sum_v\sum_x(-1)^{f(x)+f(x+v)}\) | 임의 Boolean 함수, 모든 \(n\) |
| `translated_sign_cancellation` | 평행이동 하나가 모든 부호를 뒤집으면 전체 합은 0 | 모든 \(n\) |
| `radical_obstruction_cancels` | radical 방향의 상수 도함수가 1이면 합은 0 | 명시한 도함수 가정하에 모든 \(n\) |
| `cube_character_orthogonality` | \(\sum_x(-1)^{u\cdot x}=2^n\mathbf1_{u=0}\) | 모든 \(n\) |
| `quadratic_sum_square` | 아래의 제곱 Gauss 합 공식 | 명시한 도함수 가정하에 모든 \(n\) |
| `triangle_*` | 극화 radical에서 이차 ANF 자체는 1일 수 있음을 확인 | 3변수 정확 반례 |
| `cubic_walsh_zero`, `cubic_walsh_nonzero` | \(abc\)의 Walsh 값이 6 및 \(\pm2\)임을 확인 | 3변수 정확 반례 |

여기서 `Cube n`은 `Cube 0 = Unit`, `Cube (n+1) = Bool × Cube n`인 재귀형이다.
`cubeSum`은 이 타입의 모든 원소를 정확히 한 번 더한다. 귀납 증명은 모든 차원에
적용되며, 작은 차원의 실행 결과를 큰 차원으로 추측한 정리가 아니다.

## 2. 이미 kernel로 확인한 제곱 공식의 가정

\(f:\mathbb F_2^n\to\mathbb F_2\),
\(b:\mathbb F_2^n\to\mathbb F_2^n\)에 대하여

\[
 f(x+v)=f(x)+f(v)+f(0)+b(v)\cdot x
 \qquad(\forall x,v)
\]

를 가정한다. `quadratic_sum_square`는 다음을 증명한다.

\[
 \left(\sum_x(-1)^{f(x)}\right)^2
 =2^n\sum_{v:b(v)=0}(-1)^{f(v)+f(0)}.
\]

Lean에서는 우변을 전체 cube에 대한 `if isZero (b v) then ... else 0`의 합으로
표현한다. 이 선언은 `b`의 선형성을 별도 가정하지 않는다. 실제 이차 위상에서
`b(v)=Bv`를 제공할 때 필요한 것은 위의 정확한 도함수 항등식이다. 따라서 아직
형식화하지 않은 극화 행렬 계산을 가정 속에 숨겨서 완료로 표시하지 않는다.

### 중요한 부호 조건

일반 affine quadratic 위상의 radical 장애는 \(f(v)+f(0)\)이다.
\(f(v)\)만 사용하면 상수 위상이 1인 경우부터 잘못된다.
또한 순수 이차항만 모은 \(Q\)라도 radical 위에서 항상 0이라는 주장은 거짓이다.

\[
 Q(a,b,c)=ab+ac+bc,
 \quad \operatorname{rad}B=\{000,111\},
 \quad Q(111)=1.
\]

따라서 \(\sum_p(-1)^{Q(p)}=0\)이고,
\(\sum_p(-1)^{Q(p)+p_1}=4\)이다. 두 값과 radical 방향 항등식은 kernel로 확인했다.
일반 공식의 장애 검사는 \(Q(v)+\ell(v)=0\)을 확인해야 한다.

## 3. 다음 단계의 일반 정리 후보

다음 항목은 이번 ZIP에서 **문서상의 형식화 후보**다. 완성된 Lean 정리나
kernel 검증 결과라고 간주하면 안 된다. 후보 이름은 구현을 돕기 위한 설계명이다.

### 3.1. `quadratic_gauss_rank_all_h`

입력은 \(h\), Boolean ANF의 상수·선형·상삼각 이차 계수, 그리고 그 극화 행렬
\(B\)다. \(r=\operatorname{rank}B\), \(R=\ker B\)라 하면

\[
 S_f^2=
 \begin{cases}
 2^{2h-r},&f(v)=f(0)\ \forall v\in R,\\
 0,&\text{그렇지 않으면.}
 \end{cases}
\]

추가로 \(r\)가 짝수임을 보이고
\(|S_f|=0\) 또는 \(2^{h-r/2}\)를 얻는다. 제곱형 진술을 먼저 만들면
실수 제곱근 라이브러리를 거치지 않고 원문의 정수 관측 모델을 유지할 수 있다.

필요한 미완성 연결은 다음과 같다.

1. ANF 평가의 도함수에서 `b(v)=Bv`를 도출.
2. `B`가 alternating임을 증명하고 symplectic elimination으로 rank의 짝수성 확인.
3. GF(2) row reduction의 kernel basis가 실제 kernel 전부를 생성함을 확인.
4. `card ker B = 2^(h-r)`와 radical 위 도함수의 선형성을 연결.

2변수 소거 항등식은 이미 증명되어 있다. 알고리즘이 반환하는 소거 certificate를
검사하도록 구성하면 rank 판정과 부호 계산에 같은 certificate를 재사용할 수 있다.

### 3.2. `multiHadamard_path_compile_all_q_h`

Gate AST는 signed translation과 `Htilde r = Z_r + X_r` 두 생성자를 갖는다.
chronological circuit에 대해 다음 불변식을 구조 귀납으로 보존한다.

\[
  \text{address}(x,p)=x+a+Ep,
  \qquad
  K_W(u,x)=\sum_p(-1)^{F(x,p)+u\cdot(a+Ep)}.
\]

translation에서는 위상 \(P\)를 현재 affine address에 대입하고 shift를 갱신한다.
Hadamard에서는 새 경로비트 \(p_j\)를 도입하고, Z 가지의 부호
\((1+p_j)\,\text{address}_r\)를 추가하며, 주소를 \(p_j e_r\)만큼 이동한다.
\(\deg P\le2\)이면 \(F\)의 전체 차수가 2 이하임을 동시에 보존한다.

사용자가 얻은 랭크 공식의 원문 대응점은 이 컴파일러 정리와 3.1의 합성이다.
Walsh 정리 단독으로 circuit의 물리적 관측 공간까지 얻은 것으로 표현하면 안 된다.

### 3.3. `radical_endpoint_injective`

컴파일러의 \(p\)-극화 radical을 \(R\), endpoint map을 \(E\)라 하자.
\(W^TW=2^hI\)와 원문 chart Parseval로부터

\[
 E|_R\text{ injective},\qquad k:=\dim R=h-r\le\operatorname{rank}E\le q
\]

를 얻는다. 증명 중간값을 명시적으로 유지한다.

\[
 d'=\operatorname{rank}(E|_R),\quad
 |\operatorname{supp}K_W(\cdot,x)|=2^{q-d'},\quad
 \sum_uK_W(u,x)^2=2^{q+h}.
\]

비영 항의 제곱이 \(2^{2h-r}\)이므로 \(d'=h-r=\dim R\)다.
이 증명에는 임의의 Boolean 이차식이 아니라 실제 정규화된 유니터리 회로에서
왔다는 가정이 꼭 필요하다. 임의 \((Q,E)\) 데이터에는 결론이 성립하지 않는다.

행 방향 에너지까지 쓰면 support 방정식의 \(x\) 계수도 rank \(k\)임을 얻는다.
따라서 각 입력과 각 주파수에서 비영 점이 정확히 \(2^{q-k}\)개이고 전체 support는
차원 \(2q-k\)의 affine relation이다.

### 3.4. `frequency_coset_hitting_optimal`

알려진 full-rank \(L:\mathbb F_2^q\to\mathbb F_2^k\)에 대하여
미지의 occupied coset \(Lu=d\)와 미지의 signed nonzero 값이 있는 oracle를 정의한다.
coset 대표 \(2^k\)개가 항상 하나의 비영 관측을 제공함을 보이고,
그보다 적은 고정 질의 집합은 한 coset을 놓침을 보인다.

이것은 raw scalar 관측의 **비영점 확보** 문제다. 최종 회로의 복원 문제,
정확한 gate factorization 복원 문제, quantum state-copy 학습 문제와 분리해야 한다.
마지막 미질의 coset을 추론하는 경우에도 그 위 부호를 모르면 signed 관측 복원에는
한 번의 실제 비영 질의가 더 필요함을 형식화할 수 있다.

### 3.5. `mixed_factorization_gauge`

두 블록 문제에서 알려진 가역 mixing \(C\)와 군 \(G\)에 대해
\(U_1CU_2=U'_1CU'_2\)와

\[
 g=U'_2U_2^{-1}\in G\cap C^{-1}GC,
 \quad U'_2=gU_2,
 \quad U'_1=U_1Cg^{-1}C^{-1}
\]

의 동치를 먼저 일반 군론으로 증명한다. 이후 실제 gate 군의 교집합을 계산한다.
여러 내부 경계의 국소 gauge를 모두 열거했다고 해서 전체 fiber를 생성한다는
결론은 자동으로 나오지 않는다. 더 긴 회로의 completeness는 별도 정리다.

## 4. 기존 프로젝트에 붙이는 방법

원문에서 `BV`, `bxor`, `bdot`를 사용한다고 보고한다. 이번 독립 파일의 `Cube`와
기존 `BV` 사이에 차원별 전단사 및 `xor`/`dot`/합 보존 정리를 두면 기존 chart
모듈을 바꾸지 않고 Gauss 합 항등식을 가져올 수 있다. core Lean만 유지하려면
GF(2) 행렬은 bit vector들의 배열로, 소거 결과는 검증 가능한 basis certificate로
표현하는 방식이 맞는다. Mathlib 경로를 택한다면 유한 벡터공간·bilinear form·rank
부분을 재사용할 수 있지만, 이는 별도의 의존성 결정이며 이번 파일은 이를 요구하지 않는다.

형식화 우선순위는 **컴파일러 불변식 → radical 조건 및 rank → endpoint 단사성 →
oracle 명세와 질의 하한 → 게이지 completeness**다. 단순 finite 예제 정리를 늘리는
대신 실제 수학 주장과 실행 알고리즘 사이에 남은 연결부터 채우는 순서다.
