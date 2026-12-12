# Round 16 (21-22 Nov 2026): an exact form of E F and the LP-dual G side (NOTEBOOK 13.15 draft)

Quantavane union-closed Tier 2 lane. Private (Quantavane HQ). Builds on Theorem JB (NOTEBOOK 13.3, SELF_CONTAINED.md v5 Sec. 5)
and replaces its G-side relaxation (Lemma 13.2 / Lemma 6.2 with N1, N3, N6, N7 and the kernels (I3), S2-kappa_F, (I9)) by a
relaxation that equals the ideal per-law bound at the binding laws. Everything on the T side (Lemma 13.3, N2, N4), the scalar
condition N5 and Theorem JB itself are unchanged.

Notation as NOTEBOOK 13.2. Natural logarithms; L = ln 2; h(x) = -x ln x - (1-x) ln(1-x); I(x,y) = xy(1 + tau(1-x)(1-y));
phi(x) = sqrt(h(I(x,x))/L); F(x,y) = h(xy) + qL phi(x)phi(y) - y h(x) - x h(y); R(x) = F(r,x)/(qL). For a law of X on [0,1]:
s = E X, e = E h(X), t = E phi(X). EF := E F(X, X') for INDEPENDENT copies X, X' (SU: EF = U + qL t^2 - 2 s e).

## 1. Lemma 6.6 (exact form of F; the omega bound)
Let g(u) = u + (1-u) ln(1-u) (g(1) = 1) and c_k = 1/(k(k-1)), k >= 2.

(i) For u in [0,1], g(u) = sum_{k>=2} c_k u^k (absolutely convergent; at u = 1 the sum telescopes to 1).
(ii) For x, y in [0,1]: F(x,y) = qL phi(x) phi(y) - sum_{k>=2} c_k (x - x^k)(y - y^k).
(iii) For every law of X on [0,1]: EF = qL t^2 - sum_{k>=2} c_k (s - E X^k)^2.
(iv) Put omega(x) = [x^2 - 2x g(x) + g(x^2)] / phi(x) for 0 < x < 1 and omega(0) = omega(1) = 0. Then omega >= 0 and for every
     law of X on [0,1]:   EF >= t (qL t - E omega(X)) = t E[qL phi(X) - omega(X)],
     with EQUALITY for every law supported on {0, y, 1} (any y in (0,1)). omega is continuous on [0,1] (by (v) and (vi) it tends to 0 at
     both ends), so E omega(X) is finite.

Proof. (i) g(0) = g'(0) = 0 and g''(u) = 1/(1-u) = sum_{j>=0} u^j on [0,1); integrate twice; at u = 1 use monotone convergence
(sum c_k = sum (1/(k-1) - 1/k) = 1 = g(1)).
(ii) h(xy) = -xy ln x - xy ln y - (1-xy) ln(1-xy), y h(x) = -xy ln x - y(1-x) ln(1-x), x h(y) = -xy ln y - x(1-y) ln(1-y), so
h(xy) - y h(x) - x h(y) = -(1-xy) ln(1-xy) + y(1-x) ln(1-x) + x(1-y) ln(1-y). With (1-u) ln(1-u) = g(u) - u this is
x g(y) + y g(x) - xy - g(xy). By (i) and sum c_k = 1:
x g(y) + y g(x) - xy - g(xy) = sum_k c_k [x y^k + y x^k - xy - x^k y^k] = -sum_k c_k (x - x^k)(y - y^k).
(The conventions 0 ln 0 = 0 hold at the endpoints; every identity is between continuous functions on [0,1]^2.)
(iii) Integrate (ii) against the product law; Fubini applies since |(x - x^k)(y - y^k)| <= 1 and sum c_k < infinity.
(iv) phi > 0 on (0,1): I(x,x) = x^2 (1 + tau (1-x)^2) increases on [0,1] (derivative 2x[1 + tau(1-x)(1-2x)] > 0 as tau < 1/2) from
0 to 1, so 0 < I(x,x) < 1 and h(I(x,x)) > 0 on (0,1). For k >= 2, x - x^k = 0 at x = 0 and x = 1, so with 1_(0,1) the indicator of
(0,1) and Cauchy-Schwarz:
  (E[X - X^k])^2 = (E[ sqrt(phi(X)) * (X - X^k)/sqrt(phi(X)) 1_(0,1)(X) ])^2 <= E[phi(X)] * E[(X - X^k)^2 / phi(X) 1_(0,1)(X)].
Multiply by c_k and sum (Tonelli; all terms >= 0): sum_k c_k (s - E X^k)^2 <= t E[omega(X)], because
sum_k c_k (x - x^k)^2 = x^2 sum c_k - 2x sum c_k x^k + sum c_k x^{2k} = x^2 - 2x g(x) + g(x^2) >= 0. Insert into (iii).
Equality: Cauchy-Schwarz is an equality when (X - X^k)/phi(X) is a.s. constant on {0 < X < 1}; for a law on {0, y, 1} only the atom
y lies in (0,1). QED.

Remarks. (a) The bound acts only on EF and needs no moment beyond t and E omega(X); no 2-D certificate is needed (unlike (I9)).
(b) It is exact on the laws that bind the round-15 relaxation (an atom at 0 plus an atom near the contact point y ~ 0.65; extra mass at
1 is free for it because F(1, .) = F(0, .) = 0). (c) The series of g also appears in Costa-Sadhu 2610.02295 (proof of their Lemma
"M decreasing" and eq. (tuned-F-D)), for a one-dimensional monotonicity argument; the product form (ii), its integrated form (iii) and the
phi-weighted Cauchy-Schwarz bound (iv) are not in SU, Costa-Sadhu, Jiang or Liu (searched: "Cauchy", "Schwarz", "sum_{k", "series",
"k(k-1)", "k(k+1)", "x - x^k" in the four sources, 21 Nov 2026).

Bounds used by the programs near the endpoints (part of Lemma 6.6):
(v) For 0 < x <= r: omega(x) <= x sqrt(L / (2 ln(1/x))) (increasing in x). Proof: sum c_k (x - x^k)^2 <= sum c_k x^2 = x^2;
    x^2 <= I(x,x) <= 1/2 for x <= r (I increasing, I(r,r) = 1/2) and h increases on [0,1/2], so h(I(x,x)) >= h(x^2) >= 2 x^2 ln(1/x).
(vi) For x in [1 - b, 1) with 0 < b <= 1/1000: omega(x) <= sqrt(L b ln(1/b)) / (1 - b). Proof: with eps' = 1 - x,
    sum c_k x^2 (1 - x^{k-1})^2 <= sum c_k (1 - x^{k-1}) = 1 - g(x)/x = eps' ln(1/eps')/x; and u := 1 - I(x,x) =
    2 eps' - eps'^2 - tau eps'^2 + 2 tau eps'^3 - tau eps'^4 lies in [eps', 2 eps'] subset (0, 1/e), so h(I) = h(u) >= u ln(1/u) >=
    eps' ln(1/eps') (u ln(1/u) increases on (0, 1/e)); hence omega <= sqrt(L eps' ln(1/eps'))/x <= sqrt(L b ln(1/b))/(1 - b).
(vii) (Program B) num(x) := x^2 - 2x g(x) + g(x^2) has num'(x) = -2(1-x) ln(1-x) - 2x ln(1+x) in [-2 ln 2, 2/e] on [0,1].

## 2. Lemma 6.7 (G side, LP form) and the finite inequality N8
Let X be a law with s >= m - eps and e >= z, with any CIID coupling (Theorem JB, (P_G)). From NOTEBOOK 13.2-13.4 (SU's identities):
l_G - theta beta = lx(e) + [C Rbar - sigma']_+ + mu (a* e + d0 x - U) - theta (g + 2 (s - m + eps) e), x = e - e*,
U = EF - qL t^2 + 2 s e, g = EF + Jp, Jp >= 0 (SU Lemma 2.1), lx(e) = (A0 + B') x_+ + (A0 - B') x_-,
C Rbar - sigma' = E zeta(X) + b_m m with zeta(x) = C R(x) - (x - m) h(x) - D h(x)   (D, b_m: SU's constants; EXACT, SU (2.8) not used).
Using Jp >= 0 (coefficient -theta <= 0) and Lemma 6.6(iv) (coefficient of EF is -(mu + theta) <= 0), with Dm := E[qL phi(X) - omega(X)]:
  l_G - theta beta - Psi e <= N(X) - Psi e,
  N(X) := lx(e) + [E zeta + b_m m]_+ + mu (a* e + d0 x) + mu qL t^2 - 2 (mu + theta) s e + 2 theta (m - eps) e - (mu + theta) t Dm.
(P_G) with constant Psi therefore follows from: N(X) - Psi e <= 0 for every law with s >= m - eps, e >= z.

Boxes. Cover [m - eps, 1] x [0, 1] (the possible values of (s, t); 0 <= phi <= 1) by finitely many boxes [s_lo, s_hi] x [t_lo, t_hi].
For a law whose (s, t) lies in a box, every product of moments is bounded by a LINEAR functional of the law:
  - s e >= s_lo e + z (s - s_lo)            ((s - s_lo)(e - z) >= 0), coefficient -2 (mu + theta) < 0;
  - t^2 <= (t_lo + t_hi) t - t_lo t_hi      (chord of a convex function), coefficient mu qL > 0;
  - t Dm >= t_lo Dm if Dm >= 0 and t Dm >= t_hi Dm if Dm <= 0, coefficient -(mu + theta) < 0;
  - lx(e) = max over sig of the two linear pieces; [.]_+ = max over beta in {0,1}.
So for each branch (sig, beta, dlt) in {+1,-1} x {0,1} x {+1,-1} (dlt = sign of Dm, imposed as the constraint dlt Dm >= 0):
  N(X) - Psi e <= K0 + E psi(X)  with
  psi(x) = c_h h(x) + beta zeta(x) + mu qL (t_lo + t_hi) phi(x) - 2 (mu + theta) z x - (mu + theta) t_* (qL phi(x) - omega(x)),
  c_h = lx_sig + mu (a* + d0) - 2 (mu + theta) s_lo + 2 theta (m - eps) - Psi,  lx_+ = A0 + B', lx_- = -(A0 - B'),
  K0 = (sig = +: -(A0 + B') e*; sig = -: (A0 - B') e*) + beta b_m m - mu d0 e* - mu qL t_lo t_hi + 2 (mu + theta) z s_lo,
  t_* = t_lo (dlt = +1) or t_hi (dlt = -1).
Weak LP duality: if y0 in R, y1..y6 >= 0 satisfy, for every x in [0,1],
  Phi(x) := y0 + (y1 - y2) x + (y3 - y4) phi(x) - y5 h(x) - y6 dlt (qL phi(x) - omega(x)) - psi(x) >= 0,
then for every law in the box with e >= z and dlt Dm >= 0:
  E psi <= y0 + y1 s - y2 s + y3 t - y4 t - y5 e - y6 dlt Dm <= y0 + y1 s_hi - y2 s_lo + y3 t_hi - y4 t_lo - y5 z.
**N8.** The boxes cover [m - eps, 1] x [0, 1]; every box carries all 8 branches; in each branch y1..y6 >= 0,
Phi >= 0 on [0,1], and K0 + y0 + y1 s_hi - y2 s_lo + y3 t_hi - y4 t_lo - y5 z <= 0.
N8 implies (P_G) with constant Psi. With (P_T) from N2 + N4 (NOTEBOOK 13.4, unchanged) and N5 (Gamma0 - Psi - 2 eps theta > 0),
Theorem JB gives: every finite union-closed family with a nonempty member has an element in more than a fraction c* + eps of its members.

Expanded, Phi = a0 + a1 x + a2 h(x) + a3 phi(x) + a4 omega(x) + a5 x h(x) + a6 h(r x) (R expanded):
a0 = y0; a1 = y1 - y2 + 2(mu+theta) z + beta C h_r/(qL); a2 = -y5 - c_h + beta (C r/(qL) + D - m);
a3 = y3 - y4 - y6 dlt qL - mu qL (t_lo + t_hi) + (mu+theta) t_* qL - beta C; a4 = y6 dlt - (mu+theta) t_*; a5 = beta; a6 = -beta C/(qL).

## 3. Parameters (params_r16_e360.json) and what is used from SU
eps = 9/25000 (3.6e-4), z = 77/200, a0 = 9/50, mu = 14/5, theta = 23, Psi = 39/2500 (0.0156), e1 = 1/200, the 8 minorants of round 13.
Gamma0 = 0.0324183331206 (a0 = 9/50, mu = 14/5, as round 15); N5 margin Gamma0 - Psi - 2 eps theta = 2.583331206e-4.
Float per-law sup of N/e at these parameters (LP over laws on a grid; equals the 2-atom family {0, y*} with y* = 0.650936,
pi* = 0.947488): 0.01532484 < Psi. T side float sup of Lambda_T/e: -0.0059 (not binding). N4's analytic small-e part:
theta = 23 >= 12.5 mu q = 8.198; P_m = mu (2(m - eps) - 1) - m - Gamma0 + Psi > 0 and e1 <= P_m/(3.92 mu q).
Inputs from Sadhu-Ursin used: Lemma 3.1 (budgets and fibre inequality), peeling, Lemma 6.1, S4 (kappa = 39/100, C = 13/25), Lemma 2.1
(Jp >= 0), SU's identities for U, g, sigma', and on the T side (unchanged) Prop. 2.2 / (hregular), (hproduct), (point2), (hsmall).
NO LONGER USED on the G side: the kernels (I3), S2-kappa_F and (I9), the moment-hull cuts (N6, N7), N1, SU (2.8). Still used: Theorem JB
with Lemmas 3.1 (J >= 0) and 6.1, (I8) = S4 inside Theorem JB, and on the T side (I2)-(I7) as in Lemma 6.3; only (I9), N1, N3, N6, N7 are
dropped from the proof.

## 4. Certificates and checks
gen_cert.py (float, untrusted): boxes adaptively (s-levels geometric from m - eps, t uniform, then split), dual LP per branch on a grid
with an exchange step against a 404,001-point check grid, margin 2e-5 in Phi on the grid; rational y. Output cert_r16_e360.json.
Program A certA_r16.py (Arb, 160 bits): coverage by exact area + pairwise-disjoint interiors; 8 branches per box; y >= 0; scalar bound
(Arb); Phi >= 0 by depth-first bisection with monotone enclosures of h, phi, h(r x), x h(x), and of omega via Lemma 6.6(v)/(vi) on the
end intervals and, inside, num/phi with num enclosed termwise (x^2, x g(x) and g(x^2) are each increasing), divided by the phi enclosure. N2, N4, N5 as certA_v2.py.
Program B certB_r16.py (binary64 with one-ulp outward rounding, mpmath.iv point values and scalar bounds): coverage strip by strip
(t-intervals chain from 0 to 1 in every elementary s-strip); branches; y >= 0; scalar bound in mpmath.iv; Phi >= 0 by breadth-first
bisection, coefficients recomputed in mpmath.iv, zeta enclosed as ONE function through R (one term at a time, not A's a0..a6 expansion),
omega via (v)/(vi) on the end intervals and num from endpoint values with the derivative bound (vii) inside. Both programs stop with a
LOCATED failure when the rigorous value of Phi at the midpoint of a failing interval is negative. N2, N4, N5 as certB_v2.py.
Red controls (each must FAIL in both programs): y0 of the hardest certificate lowered by 1e-4 (Phi < 0 located at x = 0.6484375);
the multipliers of the hardest box swapped with those of a neighbouring box; one box removed (coverage); one branch
removed; Psi = 3/200 (below the per-law sup; the point control at mu* gives N - Psi e = +1.99094e-4 in both programs, so no certificate
can pass); eps = 19/50000 (N5 fails).

## D2 step 34 (12 Dec 2026 14:1x +04): Theorem 6.2 (d)-(e), the bracket average of the aT terms (paper proof; Lean UCBracket)
Intuition. (13.1) per realisation carries, for each removed coordinate i in G\S, the term aT_i = E(Q_i-m)h(Q_i) - C E R(Q_i).
The SU budget wants -D e_i + b_m m there. The difference is sigma'_i - C Rbar_i (sigma' = E(Q-m)h(Q) + D e - b_m m), which can have
either sign; we only need it from below, and a negative part [C Rbar - sigma']_+ is always >= 0, so dropping the restriction
"i in G\S" (to "i in G") only makes the charged sum bigger. No hypothesis on the law is used: it is bookkeeping, and the work
is done by (i) the definition of sigma', (ii) nonnegativity of x_+, (iii) Q_i depends on the order pi only (S is a pi-prefix), so
the bracket of i is the same for every N. Units: every term is in nats per coordinate; bm (Lean) = b_m m. Extremal case: all
brackets 0 (sigma' >= C Rbar for every coordinate) gives back (13.1) with -D e_i + b_m m exactly.
Statement (G = all n coordinates, order sigma, S = S(N,sigma) the N-prefix, law p' = law of the order-sigma vector).
For k < n put Eqh_k = E(Q_k - m)h(Q_k), Rbar_k = E R(Q_k), e_k = H(A_k | A_<k) (all for p'), sig'_k = Eqh_k + D e_k - bm,
brk_k(sigma) = max(0, C Rbar_k - sig'_k). Then
 (R) sum_{k in [N,n)} aT_k + D (f(univ) - f(S)) - bm (n - |S|) >= - sum_{k<n} brk_k(sigma)      for every sigma and N <= n;
 (A) for t in [0,1]: (bm n - D f univ) t + D delta(t) - kappa (delta(t) - t delta'(t)) <= (1/n!) sum_sigma sum_{k<n} brk_k(sigma),
under the hypotheses of UCOrder.avg_order_13_1 (union-closed Fam, (I8), the F-kernel hypothesis hFb).
Proof of (R). (1) aT_k = Eqh_k - C Rbar_k by definition, so aT_k + D e_k - bm = sig'_k - C Rbar_k >= -max(0, C Rbar_k - sig'_k)
= -brk_k (since y <= max(0,y) with y = C Rbar_k - sig'_k). (2) Sum over k in [N,n): sum aT_k + D sum_{[N,n)} e_k - bm (n-N)
>= -sum_{[N,n)} brk_k. (3) Chain rule (UCThm62c2.ent_pre_chain for p'): sum_{[N,n)} e_k = H(A'_<n) - H(A'_<N); by UCOrder.ent_pre
H(A'_<g) = f(S(g,sigma)) and S(n,sigma) = univ, so this is f(univ) - f(S). (4) |S| = min(n,N) = N. (5) brk >= 0 and [N,n) is
a subset of [0,n), so -sum_{[N,n)} brk >= -sum_{k<n} brk. Chain (2)-(5) gives (R). Every inequality: (1) is y <= y_+; (5) is
x_+ >= 0; (2)-(4) are identities.
Proof of (A). avg_order_13_1: sum_sigma sum_{N<=n} w(sigma,N) B(sigma,N) + lin(t) <= 0 with w = (1/n!) Bin(n,1-t)(N) >= 0 and B the
left side of (R). By (R) and w >= 0, w B >= -w sum_k brk_k(sigma); sum_N Bin(n,1-t)(N) = 1 (UCProfile.bin_sum), so
sum_sigma sum_N w B >= -(1/n!) sum_sigma sum_k brk_k(sigma); hence lin(t) <= -sum sum w B <= (1/n!) sum_sigma sum_k brk_k. QED.
Check against NOTEBOOK 13.3 (e): there the bracket average is bounded by E_pi sum_{i in G} [C Rbar_i^pi - sigma'_i^pi]_+, exactly the
right side of (A). The paper proof does not fail; no missing inequality. NOT covered here: the T coordinates (g < n; the T-side
average needs orders that fix T, so that tT does not depend on sigma) and the Theta-integration of (A) (weights K t^(-beta-1) on
[a0,1]; the right side of (A) is constant in t, so it integrates to itself times the mass of f_Theta = 1 after normalisation).

## D2 step 35 (12 Dec 2026 14:4x +04): Theorem 6.2 (d)-(e), the T side (g < n) and the Theta-integration (paper proof; Lean UCTheta, UCTside)
Intuition. Two pieces of bookkeeping close the averaging step of NOTEBOOK 13.3 (c)-(e). (1) T side: a compatible order puts G = [0,g)
first in any order tau and then T = [g,n) in its fixed order. The T summands tT_k = (E sqrt(Q_k h(Q_k)))^2 - m e_k (k >= g) do not
involve N at all, so averaging over N ~ Bin(g, 1-t) leaves them as they are; averaging over tau leaves their tau-average. We do NOT need
that tT is tau-invariant (it is, but the proof does not use it): steps (f)-(g) apply (P_T) to the law X_k^pi order by order, so carrying
(1/g!) sum_tau tT_k(tau) is exactly what (f)-(g) consume. (2) Theta: the fixed-t inequality lin_G(t) <= B has a right side B that does
not depend on t, and the density f_Theta = K t^(-beta-1) on [a0,1] is >= 0 with mass 1, so integrating gives int lin_G f_Theta <= B,
and the left side is (bm g - D f(G)) eta - W delta(a0) by Lemma 5.2 (ii) (UCThm62d4.avg_theta). Which hypothesis does the work:
beta = 1 - D/kappa > 0 (kappa > D) for the mass computation and for K >= 0; a0 in (0,1). Units: nats per coordinate throughout; eta and W
dimensionless. Limits: g = n (T empty) gives back UCBracket.avg_bracket integrated; g = 0 (G empty) gives 0 + avg tT <= 0, i.e. the
fibre inequality restricted to T. Extremal case: brackets all 0 and no T: equality structure of SU Prop. 6.2.
Toolbox: Perm.extendDomain (orders of G extended by the identity on T), prefix law (UCPrefixLaw), chain rule (UCThm62c2.ent_pre_chain),
bracket bound (UCBracket.coord_bracket), interval-integral monotonicity, integral_rpow.
Setup. hg : g <= n; for tau in Perm(Fin g), sigma = ext(tau) in Perm(Fin n) with sigma(j) = tau(j) for j < g, sigma(k) = k for k >= g.
fG(T) = H(A_{T}) for T subset of G (T viewed inside Fin n); fG(empty) = H(const) = 0.
(S) For N <= g: S(N, ext tau) = image of S(N, tau). Proof: i in S(N, sigma) iff sigma^{-1}(i) < N. If i >= g then sigma^{-1}(i) = i >= g >= N,
  so i is in neither side. If i < g, i = e(j) and sigma^{-1}(e(j)) = e(tau^{-1}(j)) (extendDomain of tau^{-1}), whose value is tau^{-1}(j);
  so i in S(N,sigma) iff j in S(N,tau). In particular S(g, sigma) = image of Fin g = G.
(R_T) One realisation (tau, N <= g), S = S(N, tau):  Phi_G(S) + sum_{k in [g,n)} tT_k(sigma) <= sum_{k<g} brk_k(sigma).
  (i) (13.1) for the order sigma (UCOrder.real13_1_tc_order, N <= g <= n): sum_{[N,g)} aT_k - kappa(sum_{i in G\S}(f(S+i) - f(S)) - (f(G) - f(S)))
      + sum_{[g,n)} tT_k <= 0; by (S) and sum over an injective image (map_sdiff, sum_map, map_insert) the kappa bracket is
      Phi's kappa bracket for fG on Fin g (identity, no inequality).
  (ii) For k in [N,g): aT_k >= -D e_k + bm - brk_k (UCBracket.coord_bracket: y <= y_+). Sum: sum aT >= -D sum_{[N,g)} e_k + bm (g - N) - sum_{[N,g)} brk.
  (iii) Chain rule: sum_{[N,g)} e_k = H(A'_<g) - H(A'_<N) = fG(G) - fG(S) (ent_pre and (S)); |S| = N (S_card).
  (iv) brk >= 0 and [N,g) subset [0,g): sum_{[N,g)} brk <= sum_{k<g} brk.
  With Phi_G(S) = -D(fG(G) - fG(S)) + bm(g - |S|) - kappa(...): Phi_G(S) + sum tT <= [sum aT + sum_{[N,g)} brk] - kappa(...) + sum tT
      <= sum_{[N,g)} brk <= sum_{k<g} brk. Inequalities used: (ii) y <= y_+; (i) is (13.1); (iv) x_+ >= 0. All checked.
(A_T) Fixed t in [0,1]: multiply (R_T) by w = (1/g!) Bin(g,1-t)(N) >= 0, sum over tau and N in [0,g]. sum_N Bin(g,1-t)(N) = 1 (bin_sum) turns the
  N-constant terms into their (1/g!)-weighted tau-sums, and UCPrefixLaw.avg_fixed_orders (input (c), the prefix law) turns the Phi-average into
  lin_G(t) = (bm g - D fG(G)) t + D delta_G(t) - kappa(delta_G(t) - t delta_G'(t)). Result:
  lin_G(t) <= (1/g!) sum_tau sum_{k<g} brk_k(ext tau) - (1/g!) sum_tau sum_{k in [g,n)} tT_k(ext tau).
(M) Mass: int_{a0}^{1} K t^(-beta-1) dt = K (1 - a0^(-beta))/(-beta) = (beta b0/(1-b0)) (1/b0 - 1)/beta = 1 (beta != 0, b0 != 0, 1; integral_rpow
  with exponent -beta-1 != -1 and 0 not in [a0,1]).
(Theta) If lin(t) <= B for all t in [a0,1] then (bm d - D f(univ)) eta - W delta(a0) <= B: K >= 0 (beta > 0, 0 < b0 = a0^beta < 1), so
  lin(t) K t^(-beta-1) <= B K t^(-beta-1) on [a0,1]; both sides continuous (delta is a polynomial in t; t^(-beta-1) continuous on t > 0),
  integral monotone, right side = B by (M); left side = avg_theta's value after rewriting the integrand by avg_fixed. Checked.
(Thm 6.2 (d)-(e) with T side, Lean UCTside.thm62d_T) for g <= n:
  (bm g - D fG(G)) eta - W delta_G(a0) + (1/g!) sum_tau sum_{[g,n)} tT_k(ext tau) <= (1/g!) sum_tau sum_{k<g} brk_k(ext tau),
  W = (kappa - D)/(1 - b0), eta = int t K t^(-beta-1). Hypotheses: union-closed family, (I8) (hI8), F-kernel (hFb = N8 (d)), and the SU
  parameter relations (kappa > 0, beta = 1 - D/kappa > 0, b0 = a0^beta, K = beta b0/(1 - b0), 0 < a0 < 1). The paper proof does not fail; no
  missing inequality. Relation to NOTEBOOK 13.3 (e): lin_part (UCThm62d3) rewrites (bm g - D H_G) eta as eta t0 H_G - eta (t0 + D) Delta H.
Remaining for Theorem 6.2/JB after this: (f) (U-budget with mu, the l_G/l_T collection), (g) (apply (P_G), (P_T) and the budget sum),
and the delta(a0) <= (a0 - 1/2) Delta H + (1/2) E sum |x| bound from the proof of SU Lemma 6.1; inputs (I8) and N8 (d) as named hypotheses.

## Step 36 (D2, 12 Dec 2026 15:0x-15:3x): (I8) reduced to its pointwise form in Lean; the delta(a0) bound (paper proof + Lean core)
Intuition. (I8) is a statement about every law of Y in [0,1]; Appendix A.7 proves it by a supporting line: if, at the mean a, the
function psi_a(x) = (x - a + kappa) h(x) - C R(x) lies below the line kappa h(a) + lam (x - a), taking expectations kills the slope
term (E Y = a) and leaves Cov(Y, h(Y)) = E[(Y - a) h(Y)] <= kappa (h(a) - E h(Y)) + C E R(Y). Extremal case: two-point laws; the line
must touch psi_a at x = a up to C R(a), which is why the C2 check has a contact on the diagonal. At a = 0 or 1 no finite slope works
(h has infinite slope at the ends), but then the law is a point mass and (I8) reads 0 <= C E R, true because R = F(r, .)/(qL) >= 0 is
N8 (d) at y = r (phi(r) = 1). Units: all terms are nats; kappa = 39/100, C = 13/25 enter only as kappa, C >= 0.
Toolbox: Jensen-by-supporting-line; Finset sums (mul_sum, sum_add_distrib); point-mass degeneration via sum_eq_zero_iff_of_nonneg.
(I8-red) Lean UCI8.I8_of_pw: (kappa >= 0, C >= 0, R >= 0 on [0,1], PW(a) for all a in (0,1)) => (I8) for every finite law. Proof as
  above; a = 0: nu_i Y_i = 0 for all i, so nu_i h(Y_i) = 0 and nu_i Y_i h(Y_i) = 0; a = 1: nu_i (1 - Y_i) = 0, h(1) = 0; both give
  LHS = 0 <= kappa h(a) + C E R. Interior: sum_i nu_i [PW at Y_i] and sum nu = 1, sum nu Y = a. Checked.
(C2 form) slope lam = kappa h(a)/a - delta0: kappa h(a) + lam (x - a) = kappa h(a) x/a + delta0 (a - x), so Gcov(a, x) >= 0 is PW(a).
(C3/C4 form) slope lam = kappa h'(a) + h(a), h'(a) = log((1-a)/a): with KL(x||a) = h(a) + h'(a)(x - a) - h(x), PW(a) is
  (x - a)(h(x) - h(a)) <= kappa KL(x||a) + C R(x), so the A.7 test with C R >= 0 dropped implies it. Both pure algebra; Lean pw_of_Gcov, pw_of_KL.
(R >= 0) R(x) = [h(r x) + qL phi(x) - x h(r) - r h(x)]/(qL) = F(r, x)/(qL) >= 0 by N8 (d) at (r, x) with phi(r) = 1 (Lean Rr_nonneg).
Consequence (Lean UCTside.thm62d_T_pw): Theorem 6.2 (d)-(e), T side, Theta-integrated, assumes N8 (d) and PW(a) for a in (0,1) (plus the
  scalar facts kappa > 0, C >= 0, q > 0, r in [0,1], phi(r) = 1). PW is a finite interval certificate (checks C1-C4, two programs);
  it is NOT yet in Lean (needs Lean enclosures of h on boxes in a and x, and a contact argument near x = a in C2).
(delta(a0) bound, Theorem JB (e)) Claim: for t in [0,1] and every real e*,
  delta(t) <= (t - 1/2)(f(G) - d e*) + (1/2) E_pi sum_{j<d} |x_j^pi|, x_j^pi = f(S(j+1, pi)) - f(S(j, pi)) - e*,
  with delta(t) = E f(S_t) - (1 - t) f(G) (S_t keeps each index with prob. 1 - t), f(empty) = 0, pi a uniform order.
  Proof. S_t has the law of the first N elements of pi, N ~ Bin(d, 1 - t) independent (UCPrefixLaw). For one pi let u_j = x_j^pi + e*;
  f(S(N, pi)) = sum_{j<N} u_j (telescoping, f(empty) = 0), f(G) = sum_{j<d} u_j. Hence, with P_j = P(N > j),
  E_N f(S(N, pi)) - (1 - t) f(G) = sum_j u_j (P_j - (1 - t)). Since sum_{j<d} P_j = E N = d(1 - t), the e* part vanishes:
  = sum_j (u_j - e*)(P_j - (1 - t)) = (t - 1/2) sum_j (u_j - e*) + sum_j (u_j - e*)(P_j - 1/2)
  <= (t - 1/2) sum_j (u_j - e*) + (1/2) sum_j |u_j - e*|    (|P_j - 1/2| <= 1/2 as 0 <= P_j <= 1).
  Average over pi; sum_j (u_j - e*) = f(G) - d e* = Delta H for every pi. At t = a0 this is the bound used in (e). No monotonicity of
  a_j and no submodularity needed; the triangle-inequality step of NOTEBOOK 13.3 (e) is absorbed by bounding per order. Checked.
  Lean: UCDelta.delta_core (one order) and delta_core_avg (weights over orders) PROVED; red (1/4 in place of 1/2) fails.
  PENDING Lean glue: delta(d, f, t) = (1/d!) sum_pi sum_j u_j^pi (P_j - (1 - t)) from UCPrefixLaw.avg_prefix + telescoping + tail swap,
  and sum_{j<d} P(Bin(d, 1-t) > j) = d(1 - t) (UCProfile.bin_mean / tail_swap may already give it).

## Step 37 (D2, 12 Dec 2026 15:5x +04): PW for a in [2/3, 1) (checks C3/C4) in Lean; Theorem JB (f)-(g) (paper proof + Lean algebra)
Intuition. For a >= 2/3 the supporting line of slope kappa h'(a) + h(a) turns PW(a) into (x - a)(h(x) - h(a)) <= kappa KL(x||a)
(C R >= 0 dropped). For x >= 1 - a the left side is <= 0 (h is unimodal and symmetric) and KL >= 0 (Gibbs), so only x <= 1 - a <= 1/3
matters, where everything is monotone: h increases in x on [0, 1/2] and decreases in a on [1/2, 1], and
KL(x||a) = -x log a - (1 - x) log(1 - a) - h(x) is affine-decreasing in x minus an increasing h. Extremal point: a = 2/3, x = 0, where
a h(a) = 0.4243 against -kappa log(1 - a) = 0.4285 (margin 1%); kappa = 39/100 does the work (38/100 fails there). Units: nats.
Toolbox: monotone box enclosures (no derivatives), Gibbs via log y <= y - 1, kernel-evaluated Taylor log enclosures (UCEnc.logPt).
(C3) a in [2/3, 9/10], x in [0, 1 - a]. On a box [a0, a1] x [x0, x1] with x1 <= 1/2 <= a0:
  left = (a - x)(h(a) - h(x)) <= (a1 - x0) max(0, h(a0) - h(x0));  KL(x||a) >= -x1 log a1 - (1 - x1) log(1 - a0) - h(x1)
  (move x up to x1: the affine part changes by (x1 - x)(log a - log(1 - a)) >= 0 and h(x) <= h(x1); then log a <= log a1,
  log(1 - a) <= log(1 - a0)). Certificate: 10 a-strips (widths 2^-8 .. 2^-5 from 2/3 to 0.91276), 105 boxes, x-cover from 0 past
  1 - a0 in each strip; minimum slack 6.76e-4; enclosures padded 2e-9 outward on the 2^-40 grid. Program A (pw/gen_pw34.py, mpmath
  50 digits + exact fractions): bad=0. Program B: Lean kernel, `UCPW34.c3_ok` (decide +kernel; enclosures recomputed, Taylor n = 32).
(C4) a in [9/10, 1), x <= 1 - a: left <= h(a) <= h(9/10) <= 0.325084; KL(x||a) >= KL(1 - a||a) = (2a - 1)(log a - log(1 - a)) >= (4/5) log 9
  and kappa (4/5) log 9 >= 0.6855 (`c4_ok`). Checked.
Lean: UCPW34.kl_c34 (G a x for a in [2/3, 1), x in [0, 1]) rc=0 std axioms; red (first strip's h(a0) bound lowered by 1/1000) rc=1 at c3_ok.
UCPW34b.pw_c34 / pw_c34_Rr: PW(a) of UCI8 for a in [2/3, 1) with R = Rr (C R >= 0 from N8 (d)); rc=0; red (a >= 1/2) rc=1.
REMAINING for PW: C2 (1/12 <= a <= 2/3; slope kappa h(a)/a - delta0, needs R > 0 near the contact x = a, i.e. enclosures of phi from the
N8 (d) layer) and C1 (a <= 1/12). Both are the KL-type form with a contact on the diagonal; plan: divide g'(x) by (x - a), bound the two
difference quotients by monotonicity of h' and of 1/(x(1-x)) (no contact left), then integrate the sign of g' (monotoneOn_of_deriv).

(f) (collection; one order pi, then average). From (d)-(e) and the delta(a0) bound, with Delta H = sum_G x_i for every pi and
  B' = eta (t0 + D) + W (a0 - 1/2) - mu d0:  0 >= A := eta t0 H_G - sum_G [(B' + mu d0) x_i + (W/2)|x_i| + br_i] + sum_T [sq_i - m e_i]
  (averaged over pi), br = [C R-bar - sigma']_+, sq = (E sqrt(Q h(Q)))^2. Add mu (sum_i U_i - H) <= 0 (step (a)). Using
  U_i - e_i = -(1 - a*) e_i + d0 x_i - (a* e_i + d0 x_i - U_i) on G, H_G = sum_G e_i, H = H_G + sum_T e_i (chain rule) and
  (W/2)|x| + B' x = (A0 + B') x_+ + (A0 - B') x_- (A0 = W/2; case x >= 0 / x <= 0), one gets the identity
  Gamma0 H - sum_G l_G(X_i) - sum_T l_T(X_i) = A + mu (sum_i U_i - H),  Gamma0 = eta t0 - mu (1 - a*),
  so 0 >= E_pi [Gamma0 H - sum_G l_G - sum_T l_T]. (g) (P_G), (P_T): l <= Psi e_i + theta beta_i, summed: <= Psi H + theta sum beta_i
  <= (Psi + 2 eps theta) H (step (a), theta >= 0). Hence (Gamma0 - Psi - 2 eps theta) H <= E_pi A <= 0, contradicting N5
  (Gamma0 - Psi - 2 eps theta = 2.583e-4 > 0 for e369) and H > 0. Checked.
Lean: UCJBfg.collect_f (identity), fg_one (one order), jb_g_avg (finite weighted average of orders => False) rc=0 std axioms;
red (N5 weakened to > -1) rc=1 (fails at the N5 use). Inputs (P_G), (P_T), step (a), the averaged (d)-(e) output are named hypotheses;
PENDING glue: instantiate hE from UCTside.thm62d_T_pw + UCDelta2.delta_bound and the prefix-order weights of UCPrefixLaw.

## Step 38 (D2, 12 Dec 2026 16:10 +0400): check C1 of (I8) (PW for means a in (0, 1/12]) in Lean; C2 design numbers; UCJBfg red redone
Intuition. For small means the supporting line can be the tangent of psi_a(x) = (x - a + kappa) h(x) at x = a (slope h(a) + kappa h'(a)),
because psi_a is concave on (0, 1) when a <= 1/12: psi_a'' = 2 h'(x) + (x - a + kappa) h''(x) <= 0 iff
k(x) := 2x(1 - x)(log(1 - x) - log x) - x <= kappa - a, and max k = 0.30082 (at x = 0.1213) < kappa - 1/12 = 23/75 = 0.30667.
The tangent form is exactly the KL form (x - a)(h(x) - h(a)) <= kappa KL(x||a) of C3/C4 (C R >= 0 dropped). The contact at x = a is
second order and exact, so it is handled by calculus, not boxes. Extremal point: x = 0.121, where k comes within 0.006 of 23/75; kappa = 39/100
does the work (C1 holds up to a = kappa - max k = 0.089). Units: nats. Limits: x -> 0 (k -> 0, log singularity tamed by x log(1/x) -> 0);
x >= 1/2 (k <= -x).
Toolbox: Mathlib monotoneOn_of_deriv_nonneg / antitoneOn_of_deriv_nonpos, hasDerivAt_binEntropy, log t <= t - 1, kernel Taylor log enclosures.
Proof. f(x) = kappa KL(x||a) - (x - a)(h(x) - h(a)); f(a) = 0; f'(x) = F1(x) = kappa(h'(a) - h'(x)) - (h(x) - h(a)) - (x - a) h'(x), F1(a) = 0;
F1'(x) = (kappa + x - a)(1/x + 1/(1 - x)) - 2 h'(x) = [kappa + x - a - 2x(1 - x) h'(x)]/(x(1 - x)) >= 0 by k <= 23/75 and a <= 1/12.
So F1 is nondecreasing on (0, 1), F1 <= 0 on (0, a], >= 0 on [a, 1); f is antitone on [0, a] and monotone on [a, 1] (f continuous on
[0, 1]), f >= f(a) = 0. k <= 23/75: x >= 1/2 the log factor is <= 0; x <= 1/64: log(1/(8x)) <= 1/(8x) - 1 gives
k <= 2x(3 log 2 - 1) + 1/4 - x <= 0.2681; [1/64, 1/2]: 53 boxes, on [x0, x1]: k <= 2 x1(1 - x1)(la - lb) - x0 with la >= log(1 - x0),
lb <= log x0 (x(1 - x) increasing on [0, 1/2], h' decreasing). Checked.
Lean: UCPW1 (kx_bound, F1_mono, kl_c1, pw_c1, pw_c134_Rr = PW(a) for a in (0, 1/12] or [2/3, 1) with R = F(r,.)/(qL)) rc=0 std axioms;
red UCPW1_red (bound 23/75 -> 3/10 everywhere, false since max k = 0.30082) rc=1 at k_ok, and in the same red file k_false
(the check evaluates to false) builds: the red fails on the false conclusion. Program A: pw/gen_pw1.py (exact fractions + mpmath 50 digits):
boxes=53 bad=0 min_margin=2.3e-5; float grid: max k = 0.30082, min f over a in (0, 1/12], x in [0, 1] = 4e-17 (contact at x = a).
UCJBfg red redone (UCJBfg_red2): N5 made non-strict (0 <= Gamma0 - Psi - 2 eps theta), the same last step with mul_nonneg; rc=1 with
"linarith failed" at the final step (at margin 0 nothing contradicts H > 0), not a type mismatch.
C2 (a in (1/12, 2/3)) design probe (pw/explore_c2b.py, floats, NOT a certificate): with the best slope per a, the PW margin
min_x [kappa h(a) + lam (x - a) - psi_a(x)] is 2.1e-2 at a = 1/12, 7.5e-3 at a = 0.26, 1.45e-3 at 0.38, minimum 1.14e-4 at a = 0.476,
3.6e-4 at a = 2/3; C R(a) ranges 5.2e-2 .. 4.8e-4. The manuscript slope kappa h(a)/a - 8/10000 has its x = 0 contact margin only
delta0 a (6.7e-5 at a = 1/12); a per-strip rational slope (lam* = 1.089 at a = 1/12 .. 0.424 at a = 0.61) removes that and leaves one
bottleneck (a ~ 0.44 .. 0.52, x ~ 0.6, margin ~1e-4). Plan: per-strip slopes, boxes in x with enclosures of h(rx), phi(x) = sqrt(h(I(x,x))/L)
for r in its interval, an analytic small-x lemma like k_small, fine strips only in [0.40, 0.56].
