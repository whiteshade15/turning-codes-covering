# Covering complete geometric graphs by o(n²) spanning paths with a prescribed turning code

**Cyrus White (whiteshade15)**, 31 December 2026

## The question

Take n points in the plane, no three on a line. Walk through all of them once, in straight segments (crossings allowed), and note at each inner point whether you turn left or right: this word of n−2 letters is the *turning code* of the walk.
T. Antić, M. Elashmawi, J. Glišić, M. Saghafian, J. Tkadlec and C. Wenk ([arXiv:2612.11185](https://arxiv.org/abs/2612.11185), 7 December 2026) proved that, for every code, each segment between two points lies on a walk with that code. They conjectured that o(n²) walks are enough to cover all segments.

## Result

**Theorem [P].** For every ε > 0 there is n₀ such that for all n ≥ n₀, every set of n points in general position and every code w ∈ {L,R}ⁿ⁻², the edges of the complete geometric graph are covered by at most εn² spanning paths with code w.

This proves the conjecture (label `conj:covering`), for all point sets and all codes, including the zigzag code LRLR…

## Idea of the proof ([PROOF.md](PROOF.md))

1. It is enough to find, in any dense set H of segments, a spanning path with code w that uses many segments of H.
2. If the code has two equal consecutive letters far from its ends, a dense H contains a well-ordered complete bipartite piece. A path going back and forth in it can follow any code, and the double letter lets it escape to the convex hull and pick up the other points.
3. Otherwise the code is a zigzag, which is very rigid. Rotating a line alternately about its two contact points gives an injective map on directed segments. Either long runs of this map are clean, and each is part of a zigzag spanning path; or many points are "deep" inside the set, and around such points a zigzag can turn freely.

## Limits

* No rate: the proof uses Ramsey-type theorems, so it gives no explicit bound such as n^(2−c).
* The paths may cross themselves. The analogous question for plane zigzag paths (Dumitrescu, Pach, Saghafian, Scott, [arXiv:2507.10840](https://arxiv.org/abs/2507.10840)) is **not** settled here.
* The other conjectures of the paper (least and most frequent codes, decompositions) are not addressed.
* The proof was reviewed by two separate AI agents, the second without knowledge of the first review: [first report](review/REVIEW.md), [second report](review/second-reader/REVIEW2.md). No human specialist has read it.
* Weakest point: Section 4 of the proof (moves around deep points, and the parity adjustment).

## Prior work

* The peeling lemma and the covering theorem of the source paper are used, with their proofs read [C].
* [lflowers01/turning-codes-spanning-paths](https://github.com/lflowers01/turning-codes-spanning-paths) announces O(n log n) paths for points in **convex position**, and lists the general case as open. We read its description, not its proofs [S].
* Standard tools, cited without rereading the original papers [S]: Erdős's 1964 theorem on complete r-partite subhypergraphs, and the product Ramsey theorem.
* Searches made on 31 December 2026 (GitHub code search, OpenAlex, web) found no proof of the general case. This is not a guarantee of novelty.

## Checks

```
python3 verify.py            # expected last line: ALL CHECKS PASSED (about 5 s, fixed seed)
lean lean/Core.lean          # Lean 4.20.0, no Mathlib; prints the axioms used
```

* `verify.py`: exact integer tests of the lemmas on random sets, and 72 complete spanning paths built and checked. These small tests support the lemmas; they do not replace the proof.
* `lean/Core.lean`: the combinatorial core of three steps ((2.4), (4.2) and move M1), from stated properties of orientations. It does **not** check that plane points have these properties, nor the counting, the Ramsey-type theorems or the final assembly.
* `review/`: the reviewer's report (two rounds) and separate programs. `review/Vacuity.lean` shows that the hypotheses of `Core.lean` are not contradictory; compile `Core.lean` to `Core.olean` first (`lean -o Core.olean lean/Core.lean`, then `LEAN_PATH=. lean review/Vacuity.lean`).

Prepared with the help of AI (Claude). Licence: MIT.
