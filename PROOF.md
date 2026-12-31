# Covering complete geometric graphs by o(n^2) spanning paths with a prescribed turning code

Status: version 4, 31 Dec 2026. Reviewed by two separate AI agents, the second without knowledge of the first review (`review/REVIEW.md`, `review/second-reader/REVIEW2.md`); their remarks are included. No human specialist has read it.

Source of the question: Conjecture `conj:covering` of Antic, Elashmawi, Glisic, Saghafian, Tkadlec, Wenk,
"Turning Codes of Spanning Paths in Point Sets", arXiv:2612.11185v1 (7 Dec 2026).

**Theorem.** For every eps > 0 there is n0 such that for every n >= n0, every set S of n points in general
position (no three collinear) and every code w in {L,R}^(n-2), the edges of K_n[S] can be covered by at most
eps n^2 spanning paths with code w.

Paths may cross themselves, as in the source. No rate is claimed.

## 0. Conventions

A path (p_1,...,p_n) has code w when the triple (p_i,p_{i+1},p_{i+2}) turns in direction w_i. So the *letter at
the vertex* p_i is w_{i-1} (2 <= i <= n-1). For points x,y the *right* (*left*) of x->y is the open half-plane on the
right (left) of the directed line; "z is right of x->y" iff (x,y,z) turns right (R). Two facts used all the time:
orientation is invariant under cyclic shifts and changes under swaps, and

  (0.1)  (x,y,x') = R iff x' is right of x->y;   (y,x,y') = L iff y' is right of x->y.

Reversing a path reverses its code and exchanges L and R. A *double* of w is an index j with w_j = w_{j+1}.
"Hull vertex" means vertex of the convex hull CH.

**Peeling lemma** [C: lemma `lem:peeling` of the source, proof read]. If v is a hull vertex of a finite set Q,
then for each code there is a path that starts at v, visits all of Q and has that code.

**(0.2) Attaching.** Let (y_1,y_2,...) be a path, sigma the letter wanted at y_1, and X a set of points all lying on
the sigma side of y_1->y_2. Then y_1 is a hull vertex of X+y_1 and by peeling there is a path on X+y_1 ending at y_1,
with any wanted code, and the turn (x,y_1,y_2) at y_1 is sigma for whichever x precedes y_1. The same holds at the last
vertex y_m, for a set lying on the side of y_{m-1}->y_m given by the letter at y_m.

**Reduction (greedy).** It suffices to prove:

> **Main Lemma.** For all eps>0, t>=1 there is n0 such that if n>=n0, |S|=n, w is a code and H is a set of at least
> eps n^2 edges of K_n[S], then some spanning path with code w contains at least t edges of H.

Indeed take t >= 1/eps. While at least (eps/4) n^2 edges are uncovered, take a path covering at least t new ones (Main Lemma with
eps/4). This uses at most n^2/(2t) <= eps n^2/2 paths. Cover each of the remaining < eps n^2/4 edges by one path, possible by
Theorem `thm:covering` of the source [C, proof read: each edge lies on a spanning path with code w].

**Tools.**
* (E) Erdos 1964: for fixed r, m, delta, an r-partite r-uniform hypergraph on n vertices per class with at least delta n^r edges
  contains a complete r-partite subhypergraph with m vertices in each class, for n large.
  (When the classes are copies of S we keep only tuples of distinct points and get disjoint parts by first splitting S at random
  into r classes; delta changes by a constant factor.)
* (PR) Product Ramsey theorem: given a fixed number of large linearly ordered finite sets P_1..P_r, and a finite colouring of the
  triples of points of their union, there are subsets P_i' of any prescribed size m such that the colour of a triple depends only on
  how many points it has in each P_i' (and which one is which in the order). (Apply the theorem once for each type of triple: three points in one part, two and one, one in each of three parts; each application passes to subsets, so earlier gains are kept.) We use it with colour = orientation. Consequence:

  (0.3) for i != k and all q in P_k', the sign of (q,p,p') for p<p' in P_i' is a constant s(k,i). For three distinct parts the
  orientation is constant.

  So, seen from P_k', "p' is right of q->p" is the index order of P_i' or its reverse, a linear order.

**(0.4) Claim (few extreme directions).** Let o be a point, Q a finite set, Q+o in general position, k >= 1. At most 2k-1 points q in Q have
fewer than k points of Q right of o->q. Same for left.
Proof. Let q_0 be such a point. Fewer than k points of Q are right of o->q_0. The others are q_0 and the points left of o->q_0; order them
by the counterclockwise angle in [0,pi) from o->q_0. If q' is the i-th of these, the i-1 previous ones are right of o->q', so i-1 < k. QED

Fix eps, t. Put m0 = 2t+6. **Case I**: w has a double j with m0+1 <= j <= n-2-(m0+1). **Case II**: it has none, that is, w alternates on
the indices m0+1, ..., n-2-m0.

## 1. Case I

Reversing the path sends a double j to the double n-2-j. So we may suppose that some double lies in [m0+1, (n-2)/2]; let j be the
*smallest* double that is >= m0+1. Put m = m0 and p = j-m >= 1.

**Positions.** The path will be  (path on X), y_1, ..., y_m, c, d, (rest)  with |X| = p. So y_i has letter w_{p+i-1}, y_m has letter
tau = w_{j-1}, and c, d have letters w_j = w_{j+1} =: lambda. Let sigma = w_p be the letter at y_1.

**The ladder.** Let Lambda be the set of hull vertices of S. For each v not in Lambda fix three points T(v) of Lambda whose triangle
contains v in its interior (Caratheodory, general position). Remove from H the at most 3n edges uv with u in T(v). Direct each remaining edge
arbitrarily, u->v. Colour it by: whether u is in Lambda, whether v is in Lambda, and which side of u->v is *major*, i.e. contains at least
(n-2)/2 points of S (right in a tie). By pigeonhole, (E) and (PR) there are disjoint U,V with |U|=|V|=M (M as large as we like in terms of t),
all pairs uv in H and of one colour, and linear orders "<" on U and on V such that

  (1.1)  u<u' iff u' is right of u->v (for all v in V);   v<v' iff v' is right of u->v (for all u in U).

By (0.1), in a path alternating between U and V, the letter at v between u and u' is R iff u<u'; the letter at u between v and v' is L iff v<v'.
So prescribed letters at y_2..y_{m-1} impose only an up/down pattern between successive U-vertices, and another between successive
V-vertices. Every up/down pattern is realised by distinct elements of a long enough linear order, and we may leave the two smallest and
the two largest elements of U and of V unused. Choose the class of y_1 so that the sigma side of y_1->y_2 is the major side (possible:
exchanging the roles of U and V reverses the direction). This gives y_1,...,y_m with the right letters at y_2..y_{m-1} and m-1 >= t edges of H.

**The set X.** Reserve a set R0 of at most 4 points, disjoint from the ladder:
* if the class of y_m (say V) is contained in Lambda, R0 = the two smallest and two largest elements of V;
* otherwise R0 = T(y_m). It avoids the ladder: the class of y_m is disjoint from Lambda, and no point of the other class is in T(y_m).

We choose X, |X| = p, on the sigma side of y_1->y_2, avoiding R0 and the ladder. There is room:
* if p <= m, because (n-2)/2 - m - 4 >= m for n large;
* if p >= m+1, no index in [m+1, j-1] is a double, so w alternates on p, p+1, ..., j. Say y_1 = u in U, y_2 = v, w_{p+1}=R (the other cases are the same up
  to mirror image and exchange of roles). Then all letters at V-vertices are R and all letters at U-vertices are L, so by (1.1) both sequences increase
  and y_3,...,y_m are all right of y_1->y_2, while sigma = w_p = L. So the sigma side loses at most the 4 points of R0:
  (n-2)/2 - 4 >= (n-2)/2 - m >= j-m = p, as m >= 4.

By (0.2) we attach the path on X before y_1.

**Escape.** Let Z = S \ (X + ladder), contains R0, and let v=y_m, u=y_{m-1}. We look for c,d in Z with

  (1.2)  c on the tau side of u->v;  (v,c,d) = lambda;  Z \ {c,d} on the lambda side of c->d.

Take lambda = L; the other case is the mirror image.
* *v's class in Lambda.* By (1.1) R0 has two points on each side of u->v (y_m is not among the two smallest or largest). They and v are hull vertices of S,
  hence of Q = Z+v. Let v, e_1, ..., e_k be the hull vertices of Q in counterclockwise order. Two of them, e_i and e_{i'} with i<i'<=k, are on the tau side.
  Take c=e_i, d=e_{i+1}. The other points of Q, v included, are left of c->d.
* *Otherwise* v is in the interior of CH(Z), as T(v) is in Z. A line through an interior point has hull vertices of Z strictly on both sides (none on the line
  other than possibly u, which is not in Z, by general position). Take c a hull vertex of Z on the tau side, d the next hull vertex counterclockwise. All of Z\{c,d} and the interior point v
  are left of c->d.

In both cases (1.2) holds. The letter at v is tau, at c it is lambda, and by (0.2) the remaining points Z \ {c,d} are attached after d, with letter lambda at d.
This is a spanning path with code w and at least t edges of H. Case I is done.

## 2. Case II: the rotation map

Now w alternates on [m0+1, n-2-m0]; put C = m0+2.

**States.** A state is (a->b, tau), a != b in S, tau in {L,R}. There are 2n(n-1) states. Its *below* side is the tau side of a->b, its *above* side the other; k(s) is the number
of points of S above. Define psi(a->b,tau) = (b->a', tau'), tau' the other letter, where a' is the first point of S met when the ray from b through a is rotated about b towards the
below side. It is defined when the below side is not empty: then the rotation angle is in (0,pi) and a' is below. (tau=R: the ray turns counterclockwise.)
The *back wedge* of this step is the open wedge at b opposite to the wedge swept by the ray.

(2.1) psi is injective: a is recovered from (b->a',tau') by rotating back. It is undefined only on the <= 2n states with empty below side.

(2.2) In the step, no point of S lies in the swept wedge; points of the back wedge pass from above to below; a passes to above; a' and b lie on the new line. All other points of S keep their
status. (The two lines through b cut the plane in two pairs of opposite wedges; only the swept one and the back one change status. Below for (b->a',tau') is the tau' side: for tau=R, the left of b->a', which
contains the points right of a->b that are not swept.) If the back wedge is empty then k increases by exactly 1.

(2.3) For a fixed b and tau, the swept wedges of the different a are disjoint, so the back wedges are disjoint, and the total number of points in back wedges over all states is at most 2 n^2.

**Compatible states.** s is compatible if tau = w_{k(s)+1} (1 <= k+1 <= n-2). For every edge ab with k points left and k' = n-2-k right (k,k' >= 1), at least one of its states is
compatible: if w_{k+1}=R take (a->b,R), above side = left, k points. If w_{k+1}=L take (b->a,L): above = right of b->a = left of a->b, k points.

**Good windows.** Let T >= 1. The window of s is s, psi s, ..., psi^{T-1} s. It is good if all of it is defined, all T-1 back wedges are empty and C <= k(s) <= n-2-C-T.

(2.4) *A good window that contains a compatible state gives a spanning path with code w that contains the edges of its T states, and these edges are distinct.*
Proof. The states are (p_i->p_{i+1}, tau_i), i=1..T, tau alternating. *Distinct vertices:* consecutive ones are distinct, and p_{i+2} != p_i as the rotation angle is < pi. After the step
pivoting at p_{i+1}, p_i is above by (2.2), and since back wedges are empty it stays above; new points p_j are below just before they are hit. So p_j != p_i for j>i.
*Other points:* a point z of S that is not a p_i never changes status, by (2.2) with empty back wedges. No p_j with j >= 3 is above in the first state: it is below just before it is hit, and a point can pass from above
to below only through a back wedge. So the set X of the points above in s contains no p_i. It is on the side of p_1->p_2 opposite to tau_1. Let Y be the
others, not on the path: they are below in the last state, i.e. on the tau_T side of p_T->p_{T+1}. By (0.2) attach X before p_1 and Y after p_{T+1}, with the codes given by w. Letters: |X|=k=k(s), so p_i has letter
index k+i-1; at p_{i+1} the turn is tau_i and we need tau_i = w_{k+i}. The state number i has k(.) = k+i-1, so this says that state i is compatible. One of them is; tau alternates and so does w on [k,k+T], as
k >= C and k+T <= n-2-C. So all are. At p_1 the turn is the letter other than tau_1, which is w_k. QED

## 3. Case II: many good windows, or many edges near deep points

Let H have at least eps n^2 edges, let M be the set of compatible states of edges of H having at least one point on each side; |M| >= eps n^2 - n. Put T = ceil(16 t/eps) and suppose that **every
good window contains fewer than t states of M** (otherwise (2.4) finishes the proof).

Count pairs (s, s'), s' in M in the window of s. By (2.1) each s' has T preimages s, except for the at most 2nT states s' within T steps after the start of a psi-orbit (orbits
that are not cycles start at a state outside the image of psi; there are as many as states outside the domain, <= 2n). [If a cycle is shorter than T, count s with multiplicity; the count below is unchanged.] So the number of pairs is >= T|M| - 2nT^2, and good windows account for at most 2n^2 t <= eps T n^2/8.
Hence the pairs with a window that is not good number at least T(|M| - eps n^2/8 - 2nT), and since each s' is in at most T pairs, for n large

  (3.1) at least eps n^2/2 states s' of M lie in a window that is not good.

A window (of a state s) is not good because it runs out of the domain, or k(s) is outside [C, n-2-C-T], or some back wedge is not empty. The first two reasons concern O(n) windows (constant depending on T, C): the states outside the domain
are at most 2n, and by (0.4) each a (or b) is in at most O(C+T) states with fewer than C+T+1 points on one side. So at least eps n^2/3 states of M are within T steps of a step with non-empty back wedge.

**Deep points.** b in S is delta-deep if each open half-plane bounded by a line through b contains at least delta n points of S.

(3.2) *If b is not delta-deep, then for each tau fewer than 3 delta n states (a->b,tau) have a non-empty back wedge.*
Proof. Let h be an open half-plane bounded by a line through b, with fewer than delta n points; tilting the line slightly we may suppose that it contains no point of S but b. Fewer than delta n states have a in h, and fewer than delta n have a' in h
(a -> a' is injective for fixed b, tau). If a and a' are both in the opposite open half-plane h', the swept wedge, of angle < pi, is contained in h', so the back wedge is in h. Back wedges being disjoint, fewer than delta n of them are non-empty. QED

Discard every state s' of M that is within T steps of
 (a) a step with a non-empty back wedge at a b that is not delta-deep (< 6 delta n^2 steps by (3.2)), or
 (b) a step with more than K points in the back wedge (<= 2n^2/K steps by (2.3)).
A step is within T steps of at most 2T states (psi is injective, so there are at most T before it and T after it on its orbit), so at most 12 delta T n^2 + 4T n^2/K states are discarded: fewer than eps n^2/12 for delta small and K large in terms of eps, T. At least eps n^2/4 states s' of M remain. For each of them take a step (a->b,tau)
with non-empty back wedge within T steps. Then b is delta-deep, and all steps between, being within T steps of s', have at most K points in the back wedge. By (2.2) the above sides of s' and of (a->b,tau)
differ by at most T(K+2) points (each step moves at most the K points of its back wedge, the old tail and the new point).

Let D be the set of delta-deep points and kappa' = eps/(100 T). By (0.4) applied with o=a, Q=D\{a} (k = ceil(kappa' n), right and left), at most about 8 kappa' n^2 states (a->b,tau), b in D, have fewer than kappa' n points of D on one side. Each is within T steps of at most 2T states,
which makes at most about 0.16 eps n^2 states. There remain at least 0.08 eps n^2 states s' of M; an edge has 4 states. With kappa = kappa'/2 and n large enough that T(K+2)+2 <= kappa n:

  (3.3) there is a subset H' of H, |H'| >= eps n^2/50, such that each edge uv in H' has at least kappa n points of D strictly on each side.

In particular |D| >= kappa n. All constants depend on eps, t only.

## 4. Case II: using deep points

(4.1) *A delta-deep b is in the interior of at least (delta n/10)^3 triangles of S, for n large.*
Proof. Let ell = floor(delta n/9). Sort S\b by angle around b and cut it into consecutive blocks of ell points, plus possibly one shorter block; no two points are in opposite directions. The number B of full blocks satisfies (B+1)ell > n-1, and the closed arcs spanned by the
blocks are disjoint, hence so are the opposite arcs: some full block J_1, with arc [alpha,beta], has at most 2 ell points in its opposite arc [alpha+pi,beta+pi]. The open half-circle (alpha,alpha+pi) has >= 9 ell points, of which fewer than ell in J_1; so beta < alpha+pi, and (beta,alpha+pi) has more than 8 ell
points and contains a full block. Let J_2 be the last full block in it, g the angle of its first point. After J_2 there are fewer than 2 ell points before alpha+pi (an incomplete full block and the shorter one), then at most 2 ell up to beta+pi. The open half-circle (g,g+pi) has >= 9 ell points; fewer than ell are in J_2, fewer than 4 ell are after J_2 and before beta+pi;
so more than 4 ell are in (beta+pi,g+pi). Let J_3 be ell of these. For x in J_1, y in J_2, z in J_3 (angles): 0 < y-x < pi since beta < y < alpha+pi; 0 < z-y < pi since z < g+pi <= y+pi; and pi < z-x < 2pi since beta+pi < z < g+pi < alpha+2pi. So b is interior to the triangle xyz. There are ell^3 choices, and distinct choices give distinct triangles. QED

**The structure.** Consider the tuples of distinct points of S
   (u,v; b_1,A_1; b_2,A_2; b_0,A_0; b_3,A_3; r_1; c')
where each A_k = (a_k1,a_k2,a_k3) and
 (i) uv in H' (one direction chosen for each edge), b_1 in D is left of u->v, b_2 in D is right of u->v;
 (ii) b_k is interior to the triangle A_k (k=0,1,2,3), and the triangle is labelled so that a_k2 is right of a_k1->b_k, a_k3 right of a_k2->b_k, a_k1 right of a_k3->b_k;
 (iii) b_0, r_1, b_3, c' are in D, and with r_2, q defined from (b_0,r_1) below, b_3 and c' are right of q->r_2, and (c',b_3,q) = R.

*Definition of r_2, q.* r_2 is the first point met by rotating the ray b_0 r_1 counterclockwise about b_0; q is the first point met by rotating the ray r_2 b_0 clockwise about r_2. b_0 being deep, both rotations are by less than pi (each side of a line through b_0 has points of S).

(4.2) *No point z of S \ {b_0, r_1} is both right of r_1->b_0 and right of q->r_2.*
Proof. Suppose z is right of r_1->b_0 and z != r_2. The ray b_0r_1 turning counterclockwise meets z, and not before r_2, so z is left of b_0->r_2. Among the points left of b_0->r_2, q is the first one met by the ray r_2b_0 turning clockwise; so z = q or (r_2,q,z) = R,
that is, z is left of q->r_2. And z=q, z=r_2 are on the line qr_2. QED

(4.3) *There are at least c0 n^20 such tuples, c0 = c0(eps,t) > 0.*
Proof. (i): the number of (u,v,b_1,b_2) is >= |H'| (kappa n)^2. (ii): (4.1), each triangle has a labelling as in (ii). (iii): by (0.4), for each b_0 in D, all but 2 mu n of the r_1 in D have at least mu n points of D left of r_1->b_0, i.e. right of b_0->r_1;
take mu=kappa/8. The points right of b_0->r_1 that are not right of q->r_2 are in the back wedges of the two rotations (r_1 to r_2 at b_0, b_0 to q at r_2), or among r_1, r_2, q. The pairs (b_0,r_1) -> (b_0,r_2) being injective, by (2.3) all but 4n^2/K' pairs (K' a large constant) have at most K' points in each
of these back wedges. So >= (kappa n)^2/2 pairs (b_0,r_1) have >= mu n/2 points of D right of q->r_2. For two such points in general position with q exactly one of the two orders satisfies (c',b_3,q)=R. The numbers multiply. QED

By (E) with r=20 and then (PR), for m1 as large as we like in terms of t, there are disjoint sets (*parts*) U,V,B_k,A_ki (k=0..3, i=1..3), R_1, C' of m1 points such that every choice of one point in each part is a tuple as above, and
(0.3) holds for all parts. Choose b_0 in B_0 of middle index, r_1 in R_1; this fixes r_2, q. Remove r_2 and q from the parts if they are there; they enter the path only at the end. (At most two points are removed, so b_0 still has almost m1/2 elements of B_0 on each side in the index order.)

**Moves.** The path will alternate between vertices of letter L (in U, A_ki, C', and r_1, r_2) and letter R (in V, B_k, and q). At any time its last two vertices are, in some order, a point x of letter L, called the *tail*, and a point y of letter R, called the *head*.
By (0.1) the next vertex must be a point right of x->y; it replaces x if y is last, and y if x is last. For a fixed cluster k in {0,1,2,3}:
 * (M1) Head b in B_k, last vertex; any tail x. Take a triangle (a_1,a_2,a_3) of unused points, a_i in A_ki. It contains b in its interior, so some a_i is right of x->b: we can go to it.
 * (M2) Tail a in A_ki, last; head b in B_k. We can go to any b' in B_k further than b in a direction (up or down in the index order) that depends only on (k,i), by (0.3).
 * (M3) Tail a in A_ki; head b in B_k, last. We can go to any point of A_k,i+1 (index i mod 3), by (ii); or to any a' in A_ki further than a in a direction that depends only on (k,i).
 * (M4) *Leaving.* Let P be another part. There is i such that P is right of a->b for all a in A_ki, b in B_k: by (PR) this depends only on i; and for p in P, p is right of a->b iff a is left of p->b, an open half-plane bounded by a line through b, which contains a vertex of each triangle around b.
   So once the tail is in A_ki we can go to any point of P, as a new head (from a) or as a new tail (from b).

 Alternating M2 and M3 (first form), the tail turns through A_k1, A_k2, A_k3, A_k1, ... and gets where we want in at most 3 rounds.

*No repetition.* The number of moves is at most N = N(t). The sequence of parts visited is decided in advance (it depends only on the constant orientations), so in each part the constraints are an up/down pattern of length at most N between successive elements, which is realised by distinct
elements of any linear order of length >= N; the elements chosen by M1 and M3 (first form) are free. So parts of size m1 >= 10 N + 10 are enough, also with the extra requirement on B_0 made in *Parity* below, b_0 having middle index.

**The path.** (letters in brackets)
 1. r_1 [L], b_0 [R], then a_0i right of r_1->b_0 (M1), then b_0' in B_0 (M2), then moves in cluster 0.
 2. Leave to B_1 (M4, replacing the head b by b_1 in B_1), moves in cluster 1.
 3. Leave to u_1 in U (M4, replacing the tail a). Now b_1, u_1 are the last vertices. Next v_1 in V: allowed iff v_1 is right of u_1->b_1, iff b_1 is left of u_1->v_1: true by (i).
 4. Ladder u_1,v_1,u_2,v_2,...,v_t,u_{t+1}, with u_i and v_i moving in the direction "right" (0.3). It uses 2t edges of H.
 5. Next b_2 in B_2, right of u_{t+1}->v_t by (i). Moves in cluster 2.
 6. Leave to b_3 in B_3 (M4, head), moves in cluster 3, then leave to c' in C' (M4, tail): last vertices b_3', c'.
 7. Next q: allowed iff (c',b_3',q)=R: true by (iii). Next r_2: allowed iff r_2 is right of c'->q, iff c' is right of q->r_2: true by (iii). r_2 has letter L.

All vertices are distinct. Let P0 be this path, |P0| = O(1), and W = S \ P0.

**Completion.** Z_1 = points of W left of r_1->b_0, Z_2 = the others. By (4.2) Z_2 is left of q->r_2. The letter at r_1 is L and (z,r_1,b_0)=L iff z is left of r_1->b_0 (cyclic shift). The letter at r_2 is L and (q,r_2,z)=L iff z is left of q->r_2. So by (0.2) we attach Z_1 before r_1 and Z_2 after r_2,
with any codes. The result is a spanning path. Its code is w iff the letters of P0 are at the right places, i.e. the index |Z_1| of the letter of r_1 satisfies w_{|Z_1|} = L and w alternates from there to the end of P0. Since b_0 is deep, both |Z_1| and |Z_2| are at least delta n - O(1) >= m0+1, so
we are in the range where w alternates, and only the parity of |Z_1| matters.

**Parity.** |Z_1| = (number of points of S left of r_1->b_0) - (number of points of P0 left of r_1->b_0). The first move M2 from b_0 goes up or down in B_0, as imposed; make it a jump of more than N indices (there remain more than N elements beyond). All later vertices in B_0 then have their index on the same side of b_0, so by (0.3) for
the parts R_1, B_0 they are all on the same side of the line r_1b_0. The point b_0 is interior to the triangles of A_0, so for some i the points of A_0i are on the other side of this line: all of them, since R_1, B_0, A_0i are three distinct parts (0.3). In cluster 0, let the tail make a complete turn; when it is in A_0i, we may insert one more pair a' in A_0i, b' in B_0
(M3 second form, then M2). The rest of the path visits the same parts as before, and we may take the same points after shifting indices in the parts A_0i, B_0; their sides of r_1b_0 do not change; b_0, r_1, and so r_2 and q, are the same in both versions. Exactly one of a', b' is left of r_1->b_0, so |Z_1| decreases by exactly 1.
So one of the two versions has the right parity. This proves the Main Lemma in Case II, and the Theorem. QED
