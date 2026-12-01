/-
  WeylChart.BoundaryIdentifiability — Symbolic all-q, all-degree t, all-library-size m,
  all-depth L Deep Boundary Identification Theorem and Information-Theoretic Query
  Optimality Lower Bound:

    1. Stage 1 (Shift Identification): (q + 1) terminal Weyl probes at x = 0_q
       extract the accumulated net shift A_w in F_2^q of any gate word w of
       arbitrary depth L, and left-invertibility of the GF(2) parity incidence
       matrix B recovers every gate shift a_j in F_2^q uniquely.
    2. Stage 2 (Top-Down RM Peeling): for every degree bound d, top-degree weight-d
       ANF coefficients of the word phase Q_w(x) are strictly F_2-linear in the
       word parity vector B_{p,*}, independent of intermediate non-abelian path
       shifts A_{<r}. Left-invertibility of B together with D_t low-weight probes
       (|x| <= t) peels every gate polynomial P_j in RM(t, q) uniquely from d = t
       down to d = 0.
    3. Converse Necessity: whenever ker_F2(B) != {0}, an explicit constant-phase
       gauge perturbation produces a distinct library in RM(t, q)^m whose compiled
       words have strictly identical 4^q Weyl charts and 2^q x 2^q matrices.
    4. Information-Theoretic Optimality: no adaptive binary decision tree of query
       depth Q < M can identify all 2^M parameter vectors in BV M; hence Q = m(q + D_t)
       binary queries is information-theoretically optimal with constant factor 1.

  Core Lean 4 only (no mathlib, no sorry, no native_decide, no Classical.choice).
-/
import WeylChart.ReedMullerPeeling

namespace WeylChart

/-! ### 1. Coordinate access, standard basis vectors unitBV, and Stage 1 shift probes -/

/-- Coordinate projection x_r for r in Fin q. -/
def bget : {q : Nat} → BV q → Fin q → Bool
  | 0,     _,      r       => Fin.elim0 r
  | _ + 1, (a, _), ⟨0, _⟩  => a
  | _ + 1, (_, u), ⟨i + 1, h⟩ => bget u ⟨i, Nat.lt_of_succ_lt_succ h⟩

/-- Standard basis bit-vector e_r in BV q with a single 1 at coordinate r. -/
def unitBV : (q : Nat) → Fin q → BV q
  | 0,     r          => Fin.elim0 r
  | q + 1, ⟨0, _⟩     => (true, bzero q)
  | q + 1, ⟨i + 1, h⟩ => (false, unitBV q ⟨i, Nat.lt_of_succ_lt_succ h⟩)

theorem bget_bzero_all_q : {q : Nat} → (r : Fin q) → bget (bzero q) r = false
  | 0,     r          => Fin.elim0 r
  | _ + 1, ⟨0, _⟩     => rfl
  | _ + 1, ⟨i + 1, h⟩ => bget_bzero_all_q ⟨i, Nat.lt_of_succ_lt_succ h⟩

theorem bget_bxor_all_q : {q : Nat} → (u v : BV q) → (r : Fin q) →
    bget (bxor u v) r = xor (bget u r) (bget v r)
  | 0,     _,      _,      r          => Fin.elim0 r
  | _ + 1, (_, _), (_, _), ⟨0, _⟩     => rfl
  | _ + 1, (_, u), (_, v), ⟨i + 1, h⟩ => bget_bxor_all_q u v ⟨i, Nat.lt_of_succ_lt_succ h⟩

theorem bget_unitBV_all_q : {q : Nat} → (r s : Fin q) →
    bget (unitBV q r) s = Nat.beq r.1 s.1
  | 0,     r,           _           => Fin.elim0 r
  | _ + 1, ⟨0, _⟩,      ⟨0, _⟩      => rfl
  | _ + 1, ⟨0, _⟩,      ⟨j + 1, hs⟩ => by
      simp only [unitBV, bget, bget_bzero_all_q ⟨j, Nat.lt_of_succ_lt_succ hs⟩, Nat.beq]
  | _ + 1, ⟨_ + 1, _⟩,  ⟨0, _⟩      => rfl
  | _ + 1, ⟨i + 1, hr⟩, ⟨j + 1, hs⟩ => by
      simp only [unitBV, bget, bget_unitBV_all_q ⟨i, Nat.lt_of_succ_lt_succ hr⟩ ⟨j, Nat.lt_of_succ_lt_succ hs⟩]
      rfl

theorem unitBV_ne_bzero_all_q {q : Nat} (r : Fin q) : unitBV q r ≠ bzero q := by
  intro heq
  have h1 := congrArg (fun v => bget v r) heq
  rw [bget_unitBV_all_q r r, bget_bzero_all_q r, Nat.beq_refl] at h1
  cases h1

theorem bdot_unitBV_left_all_q : {q : Nat} → (r : Fin q) → (a : BV q) →
    bdot (unitBV q r) a = bget a r
  | 0,     r,          _      => Fin.elim0 r
  | q + 1, ⟨0, _⟩,     (b, u) => by
      simp only [unitBV, bdot, bdot_zero_left u, bget]
      cases b <;> rfl
  | q + 1, ⟨i + 1, h⟩, (_, u) => by
      simp only [unitBV, bdot, bget]
      change xor false (bdot (unitBV q ⟨i, Nat.lt_of_succ_lt_succ h⟩) u) =
             bget u ⟨i, Nat.lt_of_succ_lt_succ h⟩
      rw [bdot_unitBV_left_all_q ⟨i, Nat.lt_of_succ_lt_succ h⟩ u]
      cases bget u ⟨i, Nat.lt_of_succ_lt_succ h⟩ <;> rfl

theorem bget_ext_all_q : {q : Nat} → {u v : BV q} →
    (∀ r : Fin q, bget u r = bget v r) → u = v
  | 0,     (),     (),     _ => rfl
  | q + 1, (a, u), (b, v), h => by
      have h0 : a = b := h ⟨0, Nat.zero_lt_succ q⟩
      have htail : u = v := bget_ext_all_q (fun r => h ⟨r.1 + 1, Nat.succ_lt_succ r.2⟩)
      rw [h0, htail]

/-- Stage 1 Word Shift Probe Law: for ANY gate word w of arbitrary depth L,
    multiplying the terminal Weyl probes at (0_q, 0_q) and (e_r, 0_q) cancels Q_w(0_q)
    and isolates (-1)^{(A_w)_r}; consequently (q + 1) probes at x = 0_q uniquely
    determine the accumulated shift A_w in F_2^q. -/
theorem wordShift_from_boundary_probes_all_q {q : Nat}
    (w1 w2 : List (PhaseGate q)) :
    (∀ r : Fin q,
      weylChart (execWordMat w1) (bzero q) (bzero q) *
        weylChart (execWordMat w1) (unitBV q r) (bzero q) =
      pm1 (bget (evalWordShift w1) r)) ∧
    (weylChart (execWordMat w1) (bzero q) (bzero q) =
       weylChart (execWordMat w2) (bzero q) (bzero q) →
     (∀ r : Fin q,
       weylChart (execWordMat w1) (unitBV q r) (bzero q) =
         weylChart (execWordMat w2) (unitBV q r) (bzero q)) →
     evalWordShift w1 = evalWordShift w2) := by
  have hprod : ∀ (w : List (PhaseGate q)) (r : Fin q),
      weylChart (execWordMat w) (bzero q) (bzero q) *
        weylChart (execWordMat w) (unitBV q r) (bzero q) =
      pm1 (bget (evalWordShift w) r) := by
    intro w r
    rw [weylChart_word_terminal_all_q w (bzero q) (bzero q),
        weylChart_word_terminal_all_q w (unitBV q r) (bzero q),
        bdot_zero_left, bdot_unitBV_left_all_q r (evalWordShift w), ← pm1_xor]
    have hbool :
        xor (xor (evalWordPhase w (bzero q)) false)
            (xor (evalWordPhase w (bzero q)) (bget (evalWordShift w) r)) =
        bget (evalWordShift w) r := by
      cases evalWordPhase w (bzero q) <;> cases bget (evalWordShift w) r <;> rfl
    rw [hbool]
  refine ⟨hprod w1, ?_⟩
  intro h0 hr
  apply bget_ext_all_q
  intro r
  apply pm1_inj
  rw [← hprod w1 r, ← hprod w2 r, h0, hr r]

/-! ### 2. Symbolic GF(2) parity incidence algebra over Fin m -/

/-- Constructive equality test on Fin m (avoids BEq / Classical.choice). -/
def finEq {m : Nat} (i j : Fin m) : Bool := Nat.beq i.1 j.1

theorem finEq_eq_true_iff {m : Nat} (i j : Fin m) :
    finEq i j = true ↔ i = j := by
  unfold finEq
  constructor
  · intro h
    exact Fin.ext (Nat.eq_of_beq_eq_true h)
  · intro h
    rw [h]
    exact Nat.beq_refl j.1

/-- Recursive GF(2) dot product over Fin m. -/
def gf2Dot : (m : Nat) → (Fin m → Bool) → (Fin m → Bool) → Bool
  | 0,     _, _ => false
  | m + 1, u, v =>
      xor (u ⟨0, Nat.zero_lt_succ m⟩ && v ⟨0, Nat.zero_lt_succ m⟩)
          (gf2Dot m (fun i => u ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩)
                    (fun i => v ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩))

theorem gf2Dot_congr : {m : Nat} → {u1 u2 v1 v2 : Fin m → Bool} →
    (∀ j : Fin m, u1 j = u2 j) → (∀ j : Fin m, v1 j = v2 j) →
    gf2Dot m u1 v1 = gf2Dot m u2 v2
  | 0,     _,  _,  _,  _,  _,  _  => rfl
  | m + 1, u1, u2, v1, v2, hu, hv => by
      simp only [gf2Dot]
      rw [hu ⟨0, Nat.zero_lt_succ m⟩, hv ⟨0, Nat.zero_lt_succ m⟩,
          gf2Dot_congr (fun i => hu ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩)
                       (fun i => hv ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩)]

theorem gf2Dot_zero_left : (m : Nat) → (v : Fin m → Bool) →
    gf2Dot m (fun _ => false) v = false
  | 0,     _ => rfl
  | m + 1, v => by simp only [gf2Dot, Bool.false_and, gf2Dot_zero_left m]; rfl

theorem gf2Dot_zero_right : (m : Nat) → (u : Fin m → Bool) →
    gf2Dot m u (fun _ => false) = false
  | 0,     _ => rfl
  | m + 1, u => by simp only [gf2Dot, Bool.and_false, gf2Dot_zero_right m]; rfl

theorem gf2Dot_xor_left : (m : Nat) → (u1 u2 v : Fin m → Bool) →
    gf2Dot m (fun j => xor (u1 j) (u2 j)) v = xor (gf2Dot m u1 v) (gf2Dot m u2 v)
  | 0,     _,  _,  _ => rfl
  | m + 1, u1, u2, v => by
      simp only [gf2Dot,
        gf2Dot_xor_left m (fun i => u1 ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩)
                          (fun i => u2 ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩)
                          (fun i => v  ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩)]
      cases u1 ⟨0, Nat.zero_lt_succ m⟩ <;>
        cases u2 ⟨0, Nat.zero_lt_succ m⟩ <;>
        cases v  ⟨0, Nat.zero_lt_succ m⟩ <;>
        cases gf2Dot m (fun i => u1 ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩)
                       (fun i => v  ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩) <;>
        cases gf2Dot m (fun i => u2 ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩)
                       (fun i => v  ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩) <;> rfl

theorem gf2Dot_xor_right : (m : Nat) → (u v1 v2 : Fin m → Bool) →
    gf2Dot m u (fun j => xor (v1 j) (v2 j)) = xor (gf2Dot m u v1) (gf2Dot m u v2)
  | 0,     _, _,  _  => rfl
  | m + 1, u, v1, v2 => by
      simp only [gf2Dot,
        gf2Dot_xor_right m (fun i => u  ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩)
                           (fun i => v1 ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩)
                           (fun i => v2 ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩)]
      cases u  ⟨0, Nat.zero_lt_succ m⟩ <;>
        cases v1 ⟨0, Nat.zero_lt_succ m⟩ <;>
        cases v2 ⟨0, Nat.zero_lt_succ m⟩ <;>
        cases gf2Dot m (fun i => u  ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩)
                       (fun i => v1 ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩) <;>
        cases gf2Dot m (fun i => u  ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩)
                       (fun i => v2 ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩) <;> rfl

theorem gf2Dot_delta_left : {m : Nat} → (i0 : Fin m) → (v : Fin m → Bool) →
    gf2Dot m (fun j => finEq i0 j) v = v i0
  | 0,     i0,          _ => Fin.elim0 i0
  | m + 1, ⟨0, _⟩,     v => by
      simp only [gf2Dot]
      have htail : gf2Dot m (fun j => finEq (⟨0, Nat.zero_lt_succ m⟩ : Fin (m + 1))
                                             ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩)
                             (fun j => v ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩) = false := by
        calc gf2Dot m (fun j => finEq (⟨0, Nat.zero_lt_succ m⟩ : Fin (m + 1))
                                       ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩)
                       (fun j => v ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩)
            = gf2Dot m (fun _ => false) (fun j => v ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩) :=
                gf2Dot_congr (fun _ => rfl) (fun _ => rfl)
          _ = false := gf2Dot_zero_left m _
      rw [htail]
      change xor (true && v ⟨0, Nat.zero_lt_succ m⟩) false = v ⟨0, Nat.zero_lt_succ m⟩
      cases v ⟨0, Nat.zero_lt_succ m⟩ <;> rfl
  | m + 1, ⟨i + 1, hi⟩, v => by
      simp only [gf2Dot]
      have hhead : (finEq (⟨i + 1, hi⟩ : Fin (m + 1)) ⟨0, Nat.zero_lt_succ m⟩ &&
                    v ⟨0, Nat.zero_lt_succ m⟩) = false := rfl
      have htail_eq : ∀ j : Fin m,
          finEq (⟨i + 1, hi⟩ : Fin (m + 1)) ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩ =
          finEq (⟨i, Nat.lt_of_succ_lt_succ hi⟩ : Fin m) j := fun _ => rfl
      rw [hhead, gf2Dot_congr htail_eq (fun _ => rfl),
          gf2Dot_delta_left ⟨i, Nat.lt_of_succ_lt_succ hi⟩ (fun j => v ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩)]
      cases v ⟨i + 1, hi⟩ <;> rfl

theorem gf2Dot_scale_left : (m : Nat) → (c : Bool) → (u v : Fin m → Bool) →
    gf2Dot m (fun j => c && u j) v = (c && gf2Dot m u v)
  | 0,     c, _, _ => by cases c <;> rfl
  | m + 1, c, u, v => by
      simp only [gf2Dot,
        gf2Dot_scale_left m c (fun i => u ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩)
                              (fun i => v ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩)]
      cases c <;> cases u ⟨0, Nat.zero_lt_succ m⟩ <;> cases v ⟨0, Nat.zero_lt_succ m⟩ <;>
        cases gf2Dot m (fun i => u ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩)
                       (fun i => v ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩) <;> rfl

theorem gf2Dot_assoc : (k m : Nat) →
    (u : Fin k → Bool) → (B : Fin k → Fin m → Bool) → (v : Fin m → Bool) →
    gf2Dot k u (fun p => gf2Dot m (B p) v) =
    gf2Dot m (fun j => gf2Dot k u (fun p => B p j)) v
  | 0, m, _, _, v => by
      simp only [gf2Dot, gf2Dot_zero_left m v]
  | k + 1, m, u, B, v => by
      simp only [gf2Dot]
      rw [gf2Dot_assoc k m
            (fun p => u ⟨p.1 + 1, Nat.succ_lt_succ p.2⟩)
            (fun p j => B ⟨p.1 + 1, Nat.succ_lt_succ p.2⟩ j) v,
          gf2Dot_xor_left m,
          gf2Dot_scale_left m (u ⟨0, Nat.zero_lt_succ k⟩) (B ⟨0, Nat.zero_lt_succ k⟩) v]

/-- Symbolic GF(2) left-inversion lemma: if B : Fin k -> Fin m -> Bool has a GF(2)
    left-inverse Binv : Fin m -> Fin k -> Bool (Binv * B = I_m over F_2), then
    B * v1 = B * v2 implies v1 = v2 identically. -/
theorem incidence_invert_all_m {k m : Nat}
    (B : Fin k → Fin m → Bool)
    (Binv : Fin m → Fin k → Bool)
    (hinv : ∀ i j : Fin m, gf2Dot k (Binv i) (fun p => B p j) = finEq i j)
    (v1 v2 : Fin m → Bool)
    (heq : ∀ p : Fin k, gf2Dot m (B p) v1 = gf2Dot m (B p) v2) :
    ∀ i : Fin m, v1 i = v2 i := by
  intro i
  have h1 : gf2Dot k (Binv i) (fun p => gf2Dot m (B p) v1) = v1 i := by
    rw [gf2Dot_assoc k m (Binv i) B v1, gf2Dot_congr (hinv i) (fun _ => rfl),
        gf2Dot_delta_left i v1]
  have h2 : gf2Dot k (Binv i) (fun p => gf2Dot m (B p) v2) = v2 i := by
    rw [gf2Dot_assoc k m (Binv i) B v2, gf2Dot_congr (hinv i) (fun _ => rfl),
        gf2Dot_delta_left i v2]
  rw [← h1, ← h2]
  exact gf2Dot_congr (fun _ => rfl) heq

/-! ### 3. Parameterized gate libraries, top-degree word linearity, and peeling -/

/-- Compiled word from an index sequence iw : List (Fin m) and library lib : Fin m -> PhaseGate q. -/
def compileWord {m q : Nat} (lib : Fin m → PhaseGate q) : List (Fin m) → List (PhaseGate q)
  | []      => []
  | i :: ws => lib i :: compileWord lib ws

/-- Mod-2 occurrence parity of gate j in an index word iw : List (Fin m). -/
def wordParity {m : Nat} : List (Fin m) → Fin m → Bool
  | [],      _ => false
  | i :: ws, j => xor (finEq i j) (wordParity ws j)

/-- Exact GF(2) linearity of accumulated word shifts in the parity vector wordParity iw. -/
theorem evalWordShift_eq_incidence_all_q {m q : Nat}
    (lib : Fin m → PhaseGate q) :
    (iw : List (Fin m)) → (r : Fin q) →
      bget (evalWordShift (compileWord lib iw)) r =
        gf2Dot m (wordParity iw) (fun j => bget (lib j).1 r)
  | [], r => by
      simp only [compileWord, evalWordShift, bget_bzero_all_q, wordParity, gf2Dot_zero_left]
  | i :: ws, r => by
      simp only [compileWord, evalWordShift, bget_bxor_all_q, wordParity]
      rw [evalWordShift_eq_incidence_all_q lib ws r,
          gf2Dot_xor_left m (fun j => finEq i j) (wordParity ws),
          gf2Dot_delta_left i (fun j => bget (lib j).1 r)]

/-- Closure of RM(d, q) under arbitrary-depth phase-polynomial word composition. -/
theorem evalWordPhase_in_RM_all_q {m q : Nat} (d : Nat)
    (lib : Fin m → PhaseGate q)
    (hRM : ∀ j : Fin m, isRM d (lib j).2) :
    (iw : List (Fin m)) → isRM d (evalWordPhase (compileWord lib iw))
  | [] => by
      intro s _
      exact moebius_const_false_all_q s
  | i :: ws => by
      have ih := evalWordPhase_in_RM_all_q d lib hRM ws
      have hshift := (shift_rm_and_top_degree_all_q d (evalWordPhase (compileWord lib ws)) (lib i).1 ih).1
      intro s hs
      simp only [compileWord, evalWordPhase]
      rw [moebius_xor_all_q, hRM i s hs, hshift s hs]
      rfl

/-- Symbolic all-q Top-Degree Word-Linearity Theorem:
    although Q_w(x) = sum_r P_{i_r}(x + A_{<r}) evaluates intermediate gates at
    non-abelian path-shifted addresses x + A_{<r}, whenever every gate phase P_j
    lies in RM(d, q), every weight-d top-degree ANF coefficient of Q_w is strictly
    F_2-linear in the word parity vector wordParity iw! -/
theorem wordPhase_top_degree_linear_all_q {m q : Nat} (d : Nat)
    (lib : Fin m → PhaseGate q)
    (hRM : ∀ j : Fin m, isRM d (lib j).2) :
    (iw : List (Fin m)) → (s : BV q) → bweight s = d →
      moebius (evalWordPhase (compileWord lib iw)) s =
        gf2Dot m (wordParity iw) (fun j => moebius (lib j).2 s)
  | [], s, _ => by
      simp only [compileWord, evalWordPhase, moebius_const_false_all_q,
                 wordParity, gf2Dot_zero_left]
  | i :: ws, s, hs => by
      have hws_rm := evalWordPhase_in_RM_all_q d lib hRM ws
      have htop := (shift_rm_and_top_degree_all_q d
                     (evalWordPhase (compileWord lib ws)) (lib i).1 hws_rm).2 s hs
      simp only [compileWord, evalWordPhase, wordParity]
      rw [moebius_xor_all_q, htop,
          wordPhase_top_degree_linear_all_q d lib hRM ws s hs,
          gf2Dot_xor_left m (fun j => finEq i j) (wordParity ws),
          gf2Dot_delta_left i (fun j => moebius (lib j).2 s)]

/-- Top-down Reed-Muller degree peeling theorem: if all gate phases of diffLib lie in
    RM(d, q) and every compiled probe word has identically zero accumulated phase
    under a left-invertible parity incidence matrix B, then every gate phase of
    diffLib vanishes identically on all 2^q inputs! -/
theorem zero_phase_words_force_zero_polys_all_q {k m q : Nat} :
    (d : Nat) →
    (diffLib : Fin m → PhaseGate q) →
    (words : Fin k → List (Fin m)) →
    (Binv : Fin m → Fin k → Bool) →
    (∀ i j : Fin m, gf2Dot k (Binv i) (fun p => wordParity (words p) j) = finEq i j) →
    (∀ j : Fin m, isRM d (diffLib j).2) →
    (∀ (p : Fin k) (x : BV q), evalWordPhase (compileWord diffLib (words p)) x = false) →
    ∀ (j : Fin m) (x : BV q), (diffLib j).2 x = false
  | 0, diffLib, words, Binv, hinv, hRM, hzero, j, x => by
      have htop0 : ∀ i : Fin m, moebius (diffLib i).2 (bzero q) = false := by
        apply incidence_invert_all_m (fun p j' => wordParity (words p) j') Binv hinv
          (fun j' => moebius (diffLib j').2 (bzero q)) (fun _ => false)
        intro p
        rw [← wordPhase_top_degree_linear_all_q 0 diffLib hRM (words p) (bzero q) (bweight_bzero q),
            gf2Dot_zero_right,
            moebius_subcube_congr_all_q (bzero q) (g := fun _ => false) (fun y _ => hzero p y),
            moebius_const_false_all_q]
      have hall_moeb : ∀ s : BV q, moebius (diffLib j).2 s = false := by
        intro s
        by_cases hw : bweight s = 0
        · rw [(bweight_eq_zero_iff s).mp hw]; exact htop0 j
        · exact hRM j s (by omega)
      rw [← moebius_involution_all_q (diffLib j).2 x,
          moebius_subcube_congr_all_q x (g := fun _ => false) (fun s _ => hall_moeb s),
          moebius_const_false_all_q]
  | d + 1, diffLib, words, Binv, hinv, hRM, hzero, j, x => by
      have hdrop : ∀ i : Fin m, isRM d (diffLib i).2 := by
        intro i s hs
        by_cases heq : bweight s = d + 1
        · have hvec := incidence_invert_all_m (fun p j' => wordParity (words p) j') Binv hinv
            (fun j' => moebius (diffLib j').2 s) (fun _ => false)
            (by
              intro p
              rw [← wordPhase_top_degree_linear_all_q (d + 1) diffLib hRM (words p) s heq,
                  gf2Dot_zero_right,
                  moebius_subcube_congr_all_q s (g := fun _ => false) (fun y _ => hzero p y),
                  moebius_const_false_all_q])
          exact hvec i
        · exact hRM i s (by omega)
      exact zero_phase_words_force_zero_polys_all_q d diffLib words Binv hinv hdrop hzero j x

private theorem evalWordPhase_diff_of_same_shifts {m q : Nat}
    (lib1 lib2 : Fin m → PhaseGate q)
    (hshift : ∀ j : Fin m, (lib1 j).1 = (lib2 j).1) :
    (iw : List (Fin m)) → (x : BV q) →
      evalWordPhase (compileWord (fun j => ((lib1 j).1, fun y => xor ((lib1 j).2 y) ((lib2 j).2 y))) iw) x =
        xor (evalWordPhase (compileWord lib1 iw) x) (evalWordPhase (compileWord lib2 iw) x)
  | [], _ => rfl
  | i :: ws, x => by
      simp only [compileWord, evalWordPhase]
      rw [evalWordPhase_diff_of_same_shifts lib1 lib2 hshift ws (bxor x (lib1 i).1),
          hshift i]
      cases (lib1 i).2 x <;> cases (lib2 i).2 x <;>
        cases evalWordPhase (compileWord lib1 ws) (bxor x (lib2 i).1) <;>
        cases evalWordPhase (compileWord lib2 ws) (bxor x (lib2 i).1) <;> rfl

/-- MAIN THEOREM (Symbolic All-q, All-t, All-m, All-Depth Deep Boundary Identification):
    Let lib1, lib2 : Fin m -> PhaseGate q be two phase-polynomial gate libraries whose
    phases lie in RM(t, q), and let words : Fin k -> List (Fin m) be k probe words of
    ARBITRARY depth whose GF(2) parity incidence matrix B_{p, j} = wordParity (words p) j
    admits a GF(2) left-inverse Binv.
    If lib1 and lib2 agree ONLY on the (q + D_t) terminal boundary Weyl probes per word:
      - (u = e_r, x = 0_q) for r in Fin q, and
      - (u = 0_q, x) for Hamming weight |x| <= t (note x = 0_q has |0_q| = 0 <= t),
    then lib1 and lib2 have IDENTICAL shifts (lib1 j).1 = (lib2 j).1 and IDENTICAL
    phase polynomials (lib1 j).2 x = (lib2 j).2 x across ALL j in Fin m and ALL 2^q inputs! -/
theorem library_unique_of_invertible_B_all_q {k m q : Nat} (t : Nat)
    (lib1 lib2 : Fin m → PhaseGate q)
    (hRM1 : ∀ j : Fin m, isRM t (lib1 j).2)
    (hRM2 : ∀ j : Fin m, isRM t (lib2 j).2)
    (words : Fin k → List (Fin m))
    (Binv : Fin m → Fin k → Bool)
    (hinv : ∀ i j : Fin m, gf2Dot k (Binv i) (fun p => wordParity (words p) j) = finEq i j)
    (hShiftProbes : ∀ (p : Fin k) (r : Fin q),
      weylChart (execWordMat (compileWord lib1 (words p))) (unitBV q r) (bzero q) =
      weylChart (execWordMat (compileWord lib2 (words p))) (unitBV q r) (bzero q))
    (hPhaseProbes : ∀ (p : Fin k) (x : BV q), bweight x ≤ t →
      weylChart (execWordMat (compileWord lib1 (words p))) (bzero q) x =
      weylChart (execWordMat (compileWord lib2 (words p))) (bzero q) x) :
    (∀ j : Fin m, (lib1 j).1 = (lib2 j).1) ∧
    (∀ (j : Fin m) (x : BV q), (lib1 j).2 x = (lib2 j).2 x) := by
  -- Step 1: Recover identical word shifts on every probe word p, then invert B for all gate shifts.
  have hwordShift : ∀ p : Fin k,
      evalWordShift (compileWord lib1 (words p)) = evalWordShift (compileWord lib2 (words p)) := by
    intro p
    have h00 := hPhaseProbes p (bzero q) (by rw [bweight_bzero]; exact Nat.zero_le t)
    exact (wordShift_from_boundary_probes_all_q
            (compileWord lib1 (words p)) (compileWord lib2 (words p))).2 h00 (hShiftProbes p)
  have hgateShift : ∀ j : Fin m, (lib1 j).1 = (lib2 j).1 := by
    intro j
    apply bget_ext_all_q
    intro r
    exact incidence_invert_all_m (fun p j' => wordParity (words p) j') Binv hinv
      (fun j' => bget (lib1 j').1 r) (fun j' => bget (lib2 j').1 r)
      (fun p => by
        rw [← evalWordShift_eq_incidence_all_q lib1 (words p) r,
            ← evalWordShift_eq_incidence_all_q lib2 (words p) r,
            hwordShift p])
      j
  -- Step 2: Low-weight RM uniqueness forces identical word phases on all 2^q inputs.
  have hwordPhaseAll : ∀ (p : Fin k) (x : BV q),
      evalWordPhase (compileWord lib1 (words p)) x =
      evalWordPhase (compileWord lib2 (words p)) x := by
    intro p
    apply rm_determined_by_low_weight_probes_all_q t
      (evalWordPhase (compileWord lib1 (words p)))
      (evalWordPhase (compileWord lib2 (words p)))
      (evalWordPhase_in_RM_all_q t lib1 hRM1 (words p))
      (evalWordPhase_in_RM_all_q t lib2 hRM2 (words p))
    intro x hx
    have hp := hPhaseProbes p x hx
    rw [weylChart_word_terminal_all_q, weylChart_word_terminal_all_q,
        bdot_zero_left, bdot_zero_left, Bool.xor_false, Bool.xor_false] at hp
    exact pm1_inj hp
  -- Step 3: Form the difference library and peel all ANF degrees from t down to 0.
  let diffLib : Fin m → PhaseGate q :=
    fun j => ((lib1 j).1, fun x => xor ((lib1 j).2 x) ((lib2 j).2 x))
  have hdiffRM : ∀ j : Fin m, isRM t (diffLib j).2 := by
    intro j s hs
    dsimp [diffLib]
    rw [moebius_xor_all_q, hRM1 j s hs, hRM2 j s hs]
    rfl
  have hdiffZero : ∀ (p : Fin k) (x : BV q),
      evalWordPhase (compileWord diffLib (words p)) x = false := by
    intro p x
    rw [evalWordPhase_diff_of_same_shifts lib1 lib2 hgateShift (words p) x,
        hwordPhaseAll p x]
    cases evalWordPhase (compileWord lib2 (words p)) x <;> rfl
  have hpeel := zero_phase_words_force_zero_polys_all_q t diffLib words Binv hinv hdiffRM hdiffZero
  refine ⟨hgateShift, ?_⟩
  intro j x
  have hxj : xor ((lib1 j).2 x) ((lib2 j).2 x) = false := hpeel j x
  revert hxj
  cases (lib1 j).2 x <;> cases (lib2 j).2 x <;> intro hxj <;> first | rfl | cases hxj

/-! ### 4. Converse necessity when rank_F2(B) < m (constant-phase gauge ambiguity) -/

/-- Constant-phase perturbation along a GF(2) vector c : Fin m -> Bool. -/
def gaugePerturbLib {m q : Nat} (lib : Fin m → PhaseGate q) (c : Fin m → Bool) :
    Fin m → PhaseGate q :=
  fun j => ((lib j).1, fun x => xor ((lib j).2 x) (c j))

private theorem evalWordShift_gaugePerturb {m q : Nat}
    (lib : Fin m → PhaseGate q) (c : Fin m → Bool) :
    (iw : List (Fin m)) →
      evalWordShift (compileWord (gaugePerturbLib lib c) iw) =
      evalWordShift (compileWord lib iw)
  | []      => rfl
  | i :: ws => by
      simp only [compileWord, gaugePerturbLib, evalWordShift]
      rw [evalWordShift_gaugePerturb lib c ws]

private theorem evalWordPhase_gaugePerturb {m q : Nat}
    (lib : Fin m → PhaseGate q) (c : Fin m → Bool) :
    (iw : List (Fin m)) → (x : BV q) →
      evalWordPhase (compileWord (gaugePerturbLib lib c) iw) x =
        xor (evalWordPhase (compileWord lib iw) x) (gf2Dot m (wordParity iw) c)
  | [], _ => by
      simp only [compileWord, evalWordPhase, wordParity, gf2Dot_zero_left]
      rfl
  | i :: ws, x => by
      simp only [compileWord, gaugePerturbLib, evalWordPhase, wordParity]
      rw [evalWordPhase_gaugePerturb lib c ws (bxor x (lib i).1),
          gf2Dot_xor_left m (fun j => finEq i j) (wordParity ws) c,
          gf2Dot_delta_left i c]
      cases (lib i).2 x <;> cases c i <;>
        cases evalWordPhase (compileWord lib ws) (bxor x (lib i).1) <;>
        cases gf2Dot m (wordParity ws) c <;> rfl

/-- Converse Necessity Theorem: if the word parity incidence matrix B has a nonzero
    kernel vector c != 0 over F_2 (`gf2Dot m (wordParity (words p)) c = false` for all p),
    then gaugePerturbLib lib c lies in RM(t, q)^m, disagrees with lib at gate j0,
    yet produces the EXACT SAME 4^q terminal Weyl chart across ALL probe words! -/
theorem gauge_indistinguishable_of_singular_B_all_q {k m q : Nat} (t : Nat)
    (lib : Fin m → PhaseGate q)
    (hRM : ∀ j : Fin m, isRM t (lib j).2)
    (words : Fin k → List (Fin m))
    (c : Fin m → Bool) (j0 : Fin m)
    (hc_nz : c j0 = true)
    (hc_ker : ∀ p : Fin k, gf2Dot m (wordParity (words p)) c = false) :
    (∀ j : Fin m, isRM t (gaugePerturbLib lib c j).2) ∧
    (gaugePerturbLib lib c j0).2 (bzero q) ≠ (lib j0).2 (bzero q) ∧
    (∀ (p : Fin k) (u x : BV q),
      weylChart (execWordMat (compileWord (gaugePerturbLib lib c) (words p))) u x =
      weylChart (execWordMat (compileWord lib (words p))) u x) := by
  refine ⟨?_, ?_, ?_⟩
  · intro j s hs
    dsimp [gaugePerturbLib]
    rw [moebius_xor_all_q, hRM j s hs, moebius_const_all_q (c j) s]
    have hne : s ≠ bzero q := by
      intro heq; rw [heq, bweight_bzero] at hs; omega
    simp only [hne, ite_false]
    rfl
  · dsimp [gaugePerturbLib]
    rw [hc_nz]
    cases (lib j0).2 (bzero q) <;> decide
  · intro p u x
    rw [weylChart_word_terminal_all_q, weylChart_word_terminal_all_q,
        evalWordShift_gaugePerturb, evalWordPhase_gaugePerturb,
        hc_ker p, Bool.xor_false]

/-! ### 5. Information-Theoretic M-Bit Adaptive Binary Query Lower Bound -/

/-- Adaptive binary decision tree making 1-bit queries in QType and outputting a
    candidate M-bit library parameter vector in BV M. -/
inductive BinDecisionTree (QType : Type) (M : Nat) where
  | leaf  : BV M → BinDecisionTree QType M
  | query : QType → BinDecisionTree QType M → BinDecisionTree QType M → BinDecisionTree QType M

def treeDepth {QType : Type} {M : Nat} : BinDecisionTree QType M → Nat
  | .leaf _          => 0
  | .query _ t0 t1   => 1 + Nat.max (treeDepth t0) (treeDepth t1)

def evalTree {QType : Type} {M : Nat} (oracle : BV M → QType → Bool) :
    BinDecisionTree QType M → BV M → BV M
  | .leaf guess,      _     => guess
  | .query q t0 t1,   theta =>
      if oracle theta q then evalTree oracle t1 theta else evalTree oracle t0 theta

private theorem sumBV_mono {M : Nat} {f g : BV M → Int}
    (h : ∀ x : BV M, f x ≤ g x) : sumBV M f ≤ sumBV M g := by
  induction M with
  | zero => exact h ()
  | succ n ih =>
      simp only [sumBV]
      have h0 := ih (f := fun v => f (false, v)) (g := fun v => g (false, v)) (fun v => h (false, v))
      have h1 := ih (f := fun v => f (true,  v)) (g := fun v => g (true,  v)) (fun v => h (true,  v))
      omega

private theorem sumBV_const_one : (M : Nat) → sumBV M (fun _ => 1) = (2 : Int) ^ M
  | 0     => rfl
  | M + 1 => by
      simp only [sumBV, sumBV_const_one M, Int.pow_succ]
      omega

private theorem pow2_pos_int : (n : Nat) → 0 < (2 : Int) ^ n
  | 0     => by decide
  | n + 1 => by
      have ih := pow2_pos_int n
      simp only [Int.pow_succ]
      omega

private theorem pow2_mono_int : {a b : Nat} → a ≤ b → (2 : Int) ^ a ≤ (2 : Int) ^ b := by
  intro a b hab
  induction b with
  | zero =>
      have ha0 : a = 0 := by omega
      rw [ha0]; exact Int.le_refl _
  | succ n ih =>
      by_cases hle : a ≤ n
      · have h1 := ih hle
        have hpos := pow2_pos_int n
        simp only [Int.pow_succ]
        omega
      · have heq : a = n + 1 := by omega
        rw [heq]; exact Int.le_refl _

private theorem pow2_strict_lt_int {a b : Nat} (hab : a < b) :
    (2 : Int) ^ a < (2 : Int) ^ b := by
  have h1 : (2 : Int) ^ (a + 1) ≤ (2 : Int) ^ b := pow2_mono_int (by omega)
  have hpos := pow2_pos_int a
  simp only [Int.pow_succ] at h1
  omega

/-- Counting lemma: an adaptive binary decision tree of depth Q recovers at most 2^Q
    distinct parameter vectors in BV M. -/
theorem binary_tree_hit_count_le_pow2 {QType : Type} {M : Nat}
    (oracle : BV M → QType → Bool) :
    (tree : BinDecisionTree QType M) →
      sumBV M (fun theta => if evalTree oracle tree theta = theta then 1 else 0) ≤
        (2 : Int) ^ (treeDepth tree)
  | .leaf guess => by
      have hsym : ∀ theta : BV M,
          (if evalTree oracle (.leaf guess) theta = theta then (1 : Int) else 0) =
          (if theta = guess then (1 : Int) else 0) := by
        intro theta
        have hev : evalTree oracle (.leaf guess) theta = guess := rfl
        rw [hev]
        by_cases h : theta = guess
        · subst h; rfl
        · have h' : guess ≠ theta := fun heq => h heq.symm
          simp only [h, h', ite_false]
      have hd : treeDepth (.leaf guess : BinDecisionTree QType M) = 0 := rfl
      rw [sumBV_congr hsym, sumBV_delta_all_q guess (fun _ => 1), hd]
      decide
  | .query q t0 t1 => by
      have ih0 := binary_tree_hit_count_le_pow2 oracle t0
      have ih1 := binary_tree_hit_count_le_pow2 oracle t1
      have hpt : ∀ theta : BV M,
          (if evalTree oracle (.query q t0 t1) theta = theta then (1 : Int) else 0) ≤
          (if evalTree oracle t0 theta = theta then (1 : Int) else 0) +
          (if evalTree oracle t1 theta = theta then (1 : Int) else 0) := by
        intro theta
        have hev : evalTree oracle (.query q t0 t1) theta =
            (if oracle theta q then evalTree oracle t1 theta else evalTree oracle t0 theta) := rfl
        rw [hev]
        cases hq : oracle theta q
        · simp only [Bool.false_eq_true, ite_false]
          by_cases h0 : evalTree oracle t0 theta = theta <;>
            by_cases h1 : evalTree oracle t1 theta = theta <;>
            simp only [h0, h1, ite_true, ite_false] <;> omega
        · simp only [ite_true]
          by_cases h0 : evalTree oracle t0 theta = theta <;>
            by_cases h1 : evalTree oracle t1 theta = theta <;>
            simp only [h0, h1, ite_true, ite_false] <;> omega
      have hsum := sumBV_mono hpt
      rw [sumBV_add] at hsum
      have hm0 : (2 : Int) ^ (treeDepth t0) ≤ (2 : Int) ^ (Nat.max (treeDepth t0) (treeDepth t1)) :=
        pow2_mono_int (Nat.le_max_left _ _)
      have hm1 : (2 : Int) ^ (treeDepth t1) ≤ (2 : Int) ^ (Nat.max (treeDepth t0) (treeDepth t1)) :=
        pow2_mono_int (Nat.le_max_right _ _)
      simp only [treeDepth, Nat.add_comm 1, Int.pow_succ]
      omega

/-- Information-Theoretic Adaptive Binary Query Lower Bound:
    no adaptive binary query tree of depth Q = treeDepth tree < M can uniquely
    identify all 2^M parameter vectors theta in BV M (such as the M = m(q + D_t)
    independent shift + ANF bits of an m-gate RM(t, q) library). -/
theorem binary_tree_query_lower_bound {QType : Type} {M : Nat}
    (oracle : BV M → QType → Bool)
    (tree : BinDecisionTree QType M)
    (hshort : treeDepth tree < M) :
    ¬ (∀ theta : BV M, evalTree oracle tree theta = theta) := by
  intro hall
  have hhit := binary_tree_hit_count_le_pow2 oracle tree
  have hall1 : ∀ theta : BV M,
      (if evalTree oracle tree theta = theta then (1 : Int) else 0) = 1 := by
    intro theta
    simp only [hall theta, ite_true]
  rw [sumBV_congr hall1, sumBV_const_one M] at hhit
  have hlt := pow2_strict_lt_int hshort
  omega

end WeylChart
