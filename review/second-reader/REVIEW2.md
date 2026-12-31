# Independent referee report (only PROOF.md and source.tex were read)

Verdict: A settled; B correct; C no gap found. No error with a counterexample was found.

## A. Statement
- Same definitions: no three collinear; path = ordering of S, directed, crossings allowed ("not necessarily plane"); w_{i-1} = turn at p_i.
- "o(n^2)" is proved in the strongest form: n0 depends on eps only, uniform in S and w. Every path has code exactly w; reversal in
  Case I only renames (path, w), H being undirected.
- Not settled: a version with plane paths (not what conj:covering asks), and any rate.
- lem:peeling and thm:covering are the statements used. I re-read their proofs, including the appendix claims: correct.
  thm:covering says "every set S"; general position is a standing assumption there.

## B. Section 4 (all signs rederived)
- (4.1): averaging gives J_1; beta<alpha+pi, J_2, >4 ell points for J_3, and the three angle inequalities hold.
- (ii) is a consistent (counterclockwise) labelling; 20 coordinates; r_2,q depend only on (b_0,r_1), so they are harmless for (E).
- (4.2) holds, also for z=r_2, z=q; q != r_1 because r_1 is right of b_0->r_2.
- (4.3): lost points are exactly in the two back wedges (tau=R at b_0, then tau=L at r_2); injectivity gives 4n^2/K'.
- M1-M4 and steps 1-7: each turn is ori(x,y,z)=R at a head, ori(y,x,z)=L at a tail, both "z right of x->y".
- Parity: a' and b' are on opposite sides of r_1b_0; nothing else changes side; |Z_1| drops by exactly 1.
- Range of alternation: letters |Z_1| .. n-1-|Z_2|, inside [m0+1,n-2-m0].

Tests (exact 128-bit integers):
- sec4.cpp: 1784 structures in the three logged runs (parts of very different sizes, (0.3) checked on all triples, r_2,q from the
  definition on the whole S), each with both phases of w and random letters outside [m0+1,n-2-m0]: full code right every time. A word with an extra double is rejected (control).
- tri41.cpp: block construction of (4.1), 16171 cases.

## C. Sections 0-3
- Greedy count, (0.4), Case I (positions, ladder, room for X, escape), (2.1)-(2.4), (3.1)-(3.3) checked by hand. Constants: t,eps -> m0,C,T -> delta,K -> kappa,K',c0 -> m1 -> n0.
- Convex position: D is empty, (3.3) is impossible, so a good window exists; no contradiction with the fact that zigzag codes have n realisations.
- rest.cpp: (0.4), (2.1)-(2.4), (3.2), (4.2) on 7510 small sets (6.2 million good-window paths), 9173 full Case I paths. No failure.

## Presentation gaps, all closable
1. "Product Ramsey" is used for all triple types at once (3; 2+1; 1+1+1): iterate, or cite the version for several types.
2. Section 4: after removing r_2,q the parts have m1-1 or m1-2 points; say that b_0 is chosen first and stays central.
3. Section 3: the constant in "within T steps of at most 2T states" and T(K+2) are only sketched; there is slack.
4. Parity: say explicitly that q and r_2 are the same in both versions.

## Limits
- (E) and (PR) taken as known theorems; the density-to-structure passage cannot be tested numerically.
- In sec4 tests r_2 and q were almost always points of the parts (then removed), rarely background points.
- Case I tests: t=1 only. Novelty and literature not checked.
