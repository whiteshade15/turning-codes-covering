# Referee report on PROOF.md (DRAFT 2)

Verdict: **correct after the listed fixes**. I found no error that breaks the argument. The fixes are one wrong number (E1),
one lemma statement that is literally false but is used only where it is true (E2), and a few missing sentences.
This is one referee's line-by-line reading plus small-set tests. It is not a formal verification.

## 0. The source (arXiv:2612.11185)

* `conj:covering`: "For any set S of n points in general position and any code w, there is a covering of K_n[S] by o(n^2) spanning paths with
  code w." The paths are `spanning paths`, not `plane` ones, and the source says crossing paths are allowed. The Theorem is the uniform reading (n0 depends on eps
  only), the strongest natural one. The statement matches. A version with plane paths is NOT proved, and PROOF.md does not claim it.
* `lem:peeling`: proof checked, correct. It gives even a plane path starting at any hull vertex.
* `thm:covering`: all claims re-derived (hull edge; w_k != w_{k+1}; `claim:inner` both cases; `claim:onepoint` all subcases; final case split). Correct.
  One slip in the source: in `claim:onepoint`, w_3=R, "a point y left of x->s_1" must mean y in S' (s_2 is always left of x->s_1).
  Brute force: all codes, all edges, sets with n = 4..7 (58 sets): true.
* I did not check the printed number "Lemma 1.2" against a compiled PDF; the label is right.

## 1. Real errors

**E1 (4.3 and the line after it): wrong number of coordinates.** The tuple (u,v; b_1,A_1; b_2,A_2; b_0,A_0; b_3,A_3; r_1; c) has
2 + 4*4 + 2 = **20** points, not 17. Read "c0 n^20" and "r = 20". Nothing else depends on the number. (The factors in the proof of (4.3) also give n^20:
4 from (i), 12 from (ii), 4 from (iii).)

**E2 (4.2): false as written.** "No point other than b_0 is right of (or on) r_1->b_0 and right of q->r_2" fails for z = r_1, which is on the first line and
is often right of q->r_2 (188437 cases in t_lemmas.py). The proof mentions this exception; the statement does not. Correct statement: "no point of S \ {b_0, r_1}".
The completion uses only points of W = S \ P0, so it is not affected.

## 2. Gaps (all closed here)

**G1 (2.4), X and the later path vertices.** One needs that no p_j (j >= 3) is above in the first state, otherwise X meets the path. The text says only that p_j is below just
before it is hit. Closing: a point goes from above to below only through a back wedge, and these are empty; p_j is below just before it is hit, so it was below in every earlier state.

**G2 (section 3), choice of the step.** To get "all steps between have at most K points in the back wedge" say: discard every s' within T steps of (a) a step with non-empty back wedge at a non-deep b, or (b) a step with
more than K points. For a surviving s' take any step with non-empty back wedge within T steps; it is at a deep b, and every step between is also within T of s', so it has at most K points. The counts given (12 delta T n^2 and 4T n^2/K) are the right ones.

**G3 (section 4), no repeated vertices.** M2 and the second form of M3 prescribe a direction, so say why unused elements remain: the number N of moves is bounded in terms of t,
the up/down pattern inside each part is known in advance, and a pattern of length N is realised by distinct elements of an order of length >= N. In B_0, the first jump must be longer than N, and more than N elements must remain beyond it. M1 and the first
form of M3 are free: apply them to a triangle of unused points. (My first run used parts of 28 points and jump 7 and did run out; with 56 and 13 it never did.)

**G4 (parity), homogeneity used silently.** "Some A_0i is on the other side" is needed for *every* element of A_0i. It holds because R_1, B_0, A_0i are three distinct parts in (0.3). The extra pair (a',b') then puts one point on each side of r_1b_0, so |Z_1| and |Z_2| both drop
by 1. The later moves depend only on the parts, so they are unchanged.

**G5 (completion), range.** State the condition: |Z_1| >= m0+1 and |Z_2| >= m0+1. It follows from delta n - O(1). P0 has odd length and letters L,R,...,L, so w_{|Z_1|} = L suffices.

## 3. Wording

* Line 169: (0.4) must be applied to Q = D \ {a} (a may be in D).
* (4.3)(iii): "b_3 right of q->r_2" is never used by the path; only "c right of q->r_2" and (c,b_3,q)=R are. Harmless.
* (M1): "some i has A_ki right of x->b for the relevant point" is unclear. Say: "for a triangle (a_1,a_2,a_3) of unused points, some a_i is right of x->b".
* "tail" and "head" (x and y of x->y) are used in M4 before they are defined.
* `c` is used in Case I (c,d) and in Section 4; `k` is a count in Sections 0-3 and a cluster index in Section 4; M is a size in Case I and a set of states in Section 3.
* (4.3): "4n^2/K'" can be 2n^2/K'. Harmless.
* "Status: not yet reviewed" and "proof read" should be updated.

## 4. What was checked, step by step

* **Section 0.** (0.1), (0.2), effect of reversal (double j -> n-2-j), greedy count (total <= 3/4 eps n^2), (0.4): correct.
  (E) is the standard theorem; the condition may depend on r_2,q since these are functions of the coordinates (b_0,r_1), so it is still a condition on the tuple. After (E), every (b_0,r_1) in B_0 x R_1 satisfies (iii) with its own r_2,q.
  (PR) is the standard product Ramsey theorem, applied once for each type of triple; correct as used.
* **Case I.** Letter positions (y_i: w_{p+i-1}; c: w_j; d: w_{j+1}), (1.1), up/down rule, choice of the class of y_1, both subcases for X (when p >= m+1 the ladder is entirely off the sigma side, in all four sign/class cases), R0 disjoint from the ladder, and (1.2) in both cases with
  i+1 <= k so that d != v: correct. Convex position and U or V made of hull vertices are covered by the first escape case.
* **Section 2.** Signs of psi, (2.1)-(2.3), compatibility for both letters, index range [k,k+T] inside the alternating range: correct.
* **Section 3.** Constants are chosen in the order eps,t -> m0,T -> delta,K,kappa -> K',c0 -> m1 -> n, with no circularity. Short cycles are harmless (a good window has distinct vertices). (3.1), (3.2), (3.3): correct, 1/4 - 0.16 >= 0.08, divided by 4 states per edge.
* **Section 4.** (4.1): every strict inequality and block count checked. Labelling (ii), (4.2), (4.3), M1-M4, steps 1-7, both exits, completion, parity: signs correct.
* **Convex position ("does it prove too much?").** No. A hull vertex is never deep, so D is empty and (3.3) is impossible; the proof then says that some good window has t states of M. This agrees with the truth: each zigzag code has exactly n paths there and they cover all edges. Section 4 is never
  entered. Case I needs a double, and then the ladder and both exits exist also in convex position (322 full paths built).

## 5. Tests (own code, exact integers, verify.py neither imported nor run)

| file | content | result |
|---|---|---|
| t_lemmas.py | 1977 sets, n = 6..16, five families: (0.4), (2.1)-(2.4) with random letters outside the needed range, (3.2), (4.2), "lost points" claim of (4.3); (4.1) block construction for 1947 pairs (S,b), n = 40..129 | no failure except E2 |
| t_case1.py | Case I end to end, m = 4..8 (the proof has m >= 8), full code checked: convex 322, interior 26, one class on the hull 32 paths | no failure |
| t_case2.py | Section 4 end to end: 19 homogeneous clusters + r_1 + background, n up to 1214; steps 1-7, completion, parity trick, both phases, random letters outside the range: 77 configurations, 154 full paths | no failure |
| t_misc.py | `thm:covering` for n <= 7; n zigzags in convex position | no failure |

Two early failures came from my own code (suffix index of the code; direction of M3, second form) and one from parts that were too short (G3).
Limits: t_case2 builds its homogeneous clusters by hand, so it tests the moves, not (E), (PR) or the counting in Section 3 and (4.3). Those were checked by reading only. (1.2) for the interior class has the smallest sample (47 cases).

## 6. Weakest point

Section 4, "Moves" to "Parity": the mathematics is right, but index bookkeeping, distinctness and the parity change are only sketched. A reader has to rebuild G3 and G4. Second: Section 3, where the exceptional sets are carried along psi-orbits in condensed form (G2).
I tried to break both and could not.

---

# Second round (31 December 2026): PROOF.md version 3 and lean/Core.lean

(md5 PROOF.md d729c125..., Core.lean cb3527d7...)

Verdict: **PROOF.md version 3 is correct as far as I can check; no fix is required.** E1, E2, G1-G5 are resolved, and I found no new error.
The Lean statements are faithful and not vacuous. Limits are the same as in round 1: AI reading plus tests; Erdos, product Ramsey and the counting are not tested.

## Changed passages

* **(2.4)** Correct. For j >= 3, p_j is never above before it is hit; p_1, p_2 are on the line in the first state.
* **Section 3, discarding.** Correct: 6 delta n^2 * 2T = 12 delta T n^2 and (2n^2/K) * 2T = 4T n^2/K; 1/3 - 1/12 = 1/4. The chosen step itself is not of type (a) or (b), so its b is deep and it also has at most K points.
* **(4.2)** Statement and new proof correct. Points left of b_0->r_2 are those right of r_2->b_0, i.e. those met by the clockwise turn; the first is q, so any other z has (r_2,q,z) = R, i.e. (q,r_2,z) = L.
  (With strict "right of", excluding b_0 and r_1 is redundant. Harmless.)
* **(4.3)** 4 + 12 + 4 = 20 coordinates, r = 20: correct.
* **M1-M4.** Signs, and which vertex is replaced, are correct. The index i in M1 is also constant over the parts, because each tail used (r_1, A_0i, u_{t+1}, A_2i, A_1i, ...) lies in a third part; so "the sequence of parts is decided in advance" is true.
* **No repetition.** Correct: M2, M3 (second form) and the ladder compare each point with the *last* used point of the same part, so each part sees one up/down pattern. After the jump, a pattern of length <= N can be realised within N indices of its first point,
  so it neither crosses b_0 nor runs out. 10N+10 also covers the removal of r_2 and q.
* **Completion.** Both ends of the range are covered by |Z_1|, |Z_2| >= m0+1.
* **Parity.** "|Z_1| drops by exactly 1" is correct: r_1, b_0, r_2, q do not change; the points added are one on each side of r_1b_0; shifted points stay on the same side because each of A_0i and (later) B_0 lies on one side. My round-1 program already asserted exactly this in all 77 configurations.

## Notation left (optional)

* `q` is a block size in the proof of (4.1) and a point everywhere else in Section 4. This is the only one that could mislead; rename the block size.
* `C` (constant m0+2), `C'` (part) and `c'` (point) are close. `M`, `k`, `T`/`T(v)` are reused in separate sections. No statement becomes ambiguous.

## lean/Core.lean

Compiles with Lean 4.20.0, no `sorry`; axioms: none for the first two theorems, the three standard ones for `window`.

* `Orient`: swap12, swap23 are true on distinct points. `trans` is true in general position, also for its degenerate instances (p, q or r equal to s, etc.) when o is "strict right, false on repeated points".
* `no_uncovered` = (4.2). hr2 says "r_2 is the first point met", hq says "q is the first point met"; the conclusion "not right of q->r_2" is for z different from b_0, r_1, r_2, q, which is what Completion uses.
* `some_vertex_right` = M1, with the labelling (ii). The case x = a_i is allowed and true.
* `window` = the "Distinct vertices" and "Other points" parts of (2.4), indices shifted by 1 (states 0..T-1, points p_0..p_T). keep, pass, hit, line, cons, skip are (2.2) for T-1 steps with empty back wedges. It does not contain the letters or the attachment; its comment does not claim them ("core").
* Not vacuous: `Vacuity.lean` gives, in Lean, one planar 7-point model of `Orient` with all hypotheses of the first two theorems, and a 4-state psi-window on 9 convex points with all hypotheses of the third and X nonempty.
* Wording: the header says "Only the listed properties of orientation are assumed". Add "and the hypotheses written in each theorem (first point met; change of status)".

## New files

* `t_round2.py` (with `t_r2psi.py`), log `round2.log`: `Orient` hypotheses 11989343 instances of trans, hr2 1593935, hq 1328499, new (4.2) 2033077, windows 136200 (50599 with T >= 4). No failure.
* `Vacuity.lean`: compiles, no `sorry`, no non-standard axiom.
