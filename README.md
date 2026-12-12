# Union-closed families: c_UC ≥ c* + 3.69·10⁻⁴, a barrier for the method, and unions of translates

**Status: verified by two independent programs and an internal referee; not yet peer reviewed.**

**12 December 2026 (later):** c* + 369/1000000 = c* + 3.69·10⁻⁴ = 0.38325425996679779… (same method; `r16/params_r16_e369.json`, `r16/cert_r16_e369.json`, 685 boxes, 5,480 certificates). Both programs pass N5, N8, N2 and N4 (`r16/local_e369.log`), every red control is refused by both (`r16/red_r16_e369.log`), and the scalar layer is checked in Lean 4 (standard axioms only; the planted red file fails; `r16/lean/lean_build_e369.log`). N8 parts (a)-(c) and the rational check of the N2 box certificates are also in Lean 4 (see 'Not yet done'); N8 part (d), the link of N2 to the real functions, and N4 are checked by the two programs. Re-run: `sh check.sh r16e369`. At theta 23 this method stops between 3.69·10⁻⁴ and 3.70·10⁻⁴. Not yet peer reviewed.

**12 December 2026:** the bound moves on to c* + 46/125000 = c* + 3.68·10⁻⁴ = 0.38325325996679779… (same method and mathematics as round 16; only eps and Psi change: `r16/params_r16_e368.json`, `r16/cert_r16_e368.json`, 684 boxes, 5,472 certificates). Program A and Program B each pass N5, N8, N2 and N4 (`r16/local_e368.log`), every red control is refused by both (`r16/red_r16_e368.log`), and the scalar layer (N5 and the analytic part of N4, in exact rationals, with the Gamma0 and m enclosures of Program A as hypotheses) is also checked in Lean 4 with the standard axioms only, while a planted red file fails (`r16/lean/`, `lean_build_e368.log`). The box certificates N8, N2, N4 are checked by the two programs, not in Lean. Re-run: `sh check.sh r16e368`. Not yet peer reviewed.

**22 November 2026 (later):** the bound moved on to c* + 73/200000 = c* + 3.65·10⁻⁴ = 0.38325025996679779… (same method, new parameters and 5,472 certificates in `r16/params_r16_e365.json`, `r16/cert_r16_e365.json`). Both programs, all red controls and a full fresh-clone run of `sh check.sh r16e365` (commit a4750ec, `r16/fresh_clone_check_a4750ec.log`) agree with the lab and Kaggle counts. The text below describes the 9/25000 step; run `sh check.sh r16e365` for the current value.

**22 November 2026:** the bound moved from c* + 3.0·10⁻⁴ (20 November) to c* + 9/25000 = c* + 3.6·10⁻⁴. The new step is an
exact identity for the function F of the method, which turns one side of the proof into a linear program over laws
(`r16/ROUND16.md`; Lemmas 6.6 and 6.7 of the proof).

Author: Arhan Canli (Quantavane, arhan@quantavane.com). On the use of AI, see
[Authorship and the role of AI](#authorship-and-the-role-of-ai).

## The main result

A finite family of sets is union-closed if the union of any two members is a member. Frankl's union-closed sets
conjecture says that every finite union-closed family with a nonempty member has an element in at least half of its
members. Let c_UC be the largest constant for which "at least a proportion c_UC" is true.

**Theorem.** c_UC ≥ c* + 9/25000 = 0.38324525996679779…, where c* = 0.38288525996679… is the limit of the
single-coordinate entropy method (Costa and Sadhu).

This is 3.6·10⁻⁴ above the bound 0.3828852549667978 of Costa and Sadhu (arXiv:2610.02295). The proof is
computer-assisted: `r13/SELF_CONTAINED.md` (v6) is the complete proof, with every finite inequality reduced to checks
that two programs certify. The step that is new in v6 is also written out on its own in `r16/ROUND16.md`.

## The earlier work this builds on

- **Method.** A. Sadhu and T. Ursin, *An improved lower bound for union-closed families*, Zenodo,
  [doi:10.5281/zenodo.23322347](https://doi.org/10.5281/zenodo.23322347) (2026): the fibre inequalities, peeling, the
  subset average and the local inputs (I1)–(I8). Their lemmas are re-proved in `r13/SELF_CONTAINED.md` with credit.
  They claim c* + 9.2·10⁻⁵ (not refereed).
- **The constant c* and the bound improved.** S. Costa and A. Sadhu, *Beyond Liu's 0.382709 threshold for the
  union-closed sets conjecture*, [arXiv:2610.02295](https://arxiv.org/abs/2610.02295) (2026); A. Sadhu, *The exact
  ceiling of the product relaxation*, Zenodo, doi:10.5281/zenodo.22225967 (2026).
- **(I6)** rests on R. B. Boppana's inequality (arXiv:2301.09664); `r13/boppana/` certifies the form we need directly.
- The entropy method: J. Gilmer (arXiv:2211.09055); R. Alweiss, B. Huang and M. Sellke; Z. Chase and S. Lovett;
  W. Sawin; S. Cambie; L. Yu; J. Liu; Y. Jiang (references in `r13/SELF_CONTAINED.md`).

New here: one shared gap budget with per-law losses in one random order (Theorem 6.2), the Cauchy–Schwarz fibre bound
for removed coordinates (Lemma 6.1), Lemma 3.2(d), the joint kernel input (I9) and its certificate, the moment-hull
cuts (Lemma 6.4), the Jensen-free kernel bounds (Lemma 6.5), the finite inequalities N1–N7, and in v6 the exact form
F(x,y) = qL φ(x)φ(y) − Σ_{k≥2} (x − x^k)(y − y^k)/(k(k−1)) with the φ-weighted Cauchy–Schwarz bound
E F(X,X′) ≥ t E[qL φ(X) − ω(X)], exact on every law on {0, y, 1} (Lemma 6.6), and the G side as a linear program over laws
with dual certificates (Lemma 6.7, the finite inequality N8). The power series of g(u) = u + (1 − u) log(1 − u) used in
Lemma 6.6 also appears in Costa and Sadhu (arXiv:2610.02295), in a one-dimensional monotonicity argument. The previous
version (c* + 3.0·10⁻⁴, proof v5, without Lemmas 6.6 and 6.7) is commit 2830d88 of this repository; v6 still contains it
(Lemmas 6.2–6.5 with N1–N7), and its programs and parameter file (`r13/certA_v2.py`, `r13/certB_v2.py`,
`r13/params_r15_e300.json`) are still here. Proof v4 (c* + 2.9·10⁻⁴) is commit 41a2e8f.

## Checking it: one command

    PYTHON=/path/to/python sh check.sh          # Python with python-flint and mpmath; about 2 hours on one core
    PYTHON=/path/to/python sh check.sh r15      # the previous value c* + 3.0·10⁻⁴ instead; about 1.5-2 hours
    PYTHON=/path/to/python sh check.sh r15full  # as r15, plus Program B on N4 and N3, about 16-18 hours

- **Program A** (`r16/certA_r16.py`, python-flint/Arb) and **Program B** (`r16/certB_r16.py`, binary64 intervals
  widened outward plus mpmath.iv), written separately, certify N5, N8, N2 and N4 for `r16/params_r16_e360.json` with the
  5,456 dual certificates in `r16/cert_r16_e360.json` (682 boxes × 8 branches, 1.9 MB, SHA-256 15dd1f7f…; made by the
  floating-point generator `r16/gen_cert.py`, which is not trusted and not needed for checking). Both programs recompute
  every inequality from the parameter file and read only the boxes, branches and rational multipliers from the
  certificate file. Recorded counts (22 November 2026): N5 margin 2.5833·10⁻⁴; N8 PASS with worst scalar bound
  −3.85·10⁻⁵ (35,327,314 intervals in A, 67,588,994 in B); N2 38,814; N4 6,055,039 (A), 6,052,229 (B); all PASS
  (`r16/certA_r16_e360.log`, `r16/certB_r16_e360.log`; hashes `r16/hashes_r16_e360.txt`, which refer to the lab
  copies). A full run of `sh check.sh` from a fresh clone of this repository at commit cebb34f (22 November 2026,
  1 h 24 min) reproduced every count of both programs and refused every red control (`r16/fresh_clone_check_cebb34f.log`).
- **Red controls** (each must be refused by both programs), run by `check.sh` in about 10 seconds or on their own with
  `sh r16/run_red_r16.sh /path/to/python params_r16_e360.json cert_r16_e360.json` (inputs built by `r16/make_red.py`):
  the hardest certificate's y0 lowered by 10⁻⁴; the hardest box given a neighbouring box's multipliers; one box
  removed; one branch removed; Ψ = 3/200, below the floating-point per-law supremum, together with a point control at
  the binding two-atom law, where N − Ψe = +1.99·10⁻⁴ in both programs, so no certificate can pass there; and
  ε = 19/50000, which fails N5. Log: `r16/red_r16_e360.log`.
- **The previous value** c* + 3.0·10⁻⁴ (`sh check.sh r15`): Program A (`r13/certA_v2.py`) and Program B
  (`r13/certB_v2.py`) certify N1–N7 for `r13/params_r15_e300.json`. Recorded counts
  (fresh clone at the lab's commit 9ddf4556): N5 margin 5.8333·10⁻⁵; N1 757; N2 38,814; N6 232,393; N7 272,367;
  N4 3,734,909 (A), 3,732,593 (B); N3 43,249,271 boxes (A), 226,118,751 (B); all PASS (`r13/certA_r15_e300_cap30M.log`
  and `r13/certA_r15_e300.log`, `r13/fresh_clone/fresh_certA_r15_e300.log`, `r13/fresh_clone/fresh_certB_r15_e300.log`;
  hashes `r13/hashes_r15_e300.txt`, which refer to the lab copies).
  Its red controls (each must fail): eps = 3.05·10⁻⁴ fails N5 in both programs (run by `check.sh r15`); a six-component cut
  made negative at x = 0 fails N7 (Program A, located; Program B by its value −10⁻⁶ at x = 0); Ψ below its float
  supremum and the six-component cuts removed are refused as point controls in both programs
  (`r13/redpoint300_final.log`); earlier parameter sets have their own controls (Section 8 of the proof).
- **The certified inputs** (I1)–(I8), by two programs each, after a code audit: `r13/lane1_fixed/` (Program A
  `progA_checks.py` groups SC, K, W, Z, C, H, G1–G4 and `closure.py`; Program B `progB.c`, C with MPFR), logs in
  `r13/lane1_fixed/logs/`. (I9), used only by the 3.0·10⁻⁴ proof and earlier: `r13/jk_kernels/` (group GK2, both
  programs, red controls). Boppana: `r13/boppana/`.
  These were run in the lab on 18–19 November 2026; their scripts contain the lab's paths.

## Also here

- **Proposition P** (`barrier/PROPOSITION_P.md`): the product measure Bern(m − ε)ⁿ satisfies every input of the
  Sadhu–Ursin method and of ours for ε ≥ 1.205·10⁻³, so no argument of that kind can go past c* + 1.205·10⁻³ = 0.38409.
  Certified by two programs, red controls, an internal referee (VALID WITH FIXES). It is a statement about the method.
- **Unions of translates** (`translates/note.pdf`): for a finite group G and R ⊆ G, the family of unions of left
  translates of R satisfies avg F_L(R) + avg F_L(R⁻¹) ≥ |G|, with equality exactly for right cosets; so the conjecture
  holds for F_L(R) whenever R⁻¹ = α(gRh) for an automorphism α. This extends Aaronson, Ellis and Leader's theorem for
  abelian groups and is a quantitative form of the duality of Johnson and Vaughan for these families. Internal referee
  VALID WITH FIXES; exhaustive checks in groups of order up to 27 (`translates/`). The general non-abelian case is open.

- **Lemma F** (`lemma_f/LEMMA_F.md`): for a finite union-closed family and independent uniform members A and B, the identity
  log|F| - Σᵢ Uᵢ = Σᵢ E d(Qᵢ(A_<ᵢ)Qᵢ(B_<ᵢ) ‖ Qᵢ(A_<ᵢ ∪ B_<ᵢ)), and its consequence that a coordinate forced present by one
  copy's prefix is, on average, nearly forced present at the union's prefix: the expected absence probabilities there, summed
  over coordinates, are at most the slack log|F| − Σᵢ Uᵢ (at most 2ε log|F| when every abundance is at most c* + ε, by Sadhu and
  Ursin's budget Σᵢ Vᵢ ≤ log|F|). Two internal referees (VALID; VALID WITH FIXES, applied); two separately written numerical
  checks (the second with two red controls). It does not by itself improve the constant.

The few files edited for this public copy (status sentences, local paths) are listed with their hashes in
`PUBLIC_COPY_CHANGES.md`.

## Lean status, lemma by lemma

One line per lemma of the manuscript (v7 numbering), so that readers see exactly how far the formal proof goes.
PROVED = a Lean 4 theorem builds (Mathlib, standard axioms only, the planted red copy fails; build lines in
`r16/lean/enc/lean_enc.log`); ASSUMED = enters the Lean statements as a hypothesis (certified by our two programs);
PENDING = not yet in Lean. All laws are finite in Lean, which is all a finite family produces. Updated 12 December 2026.

- Lemma 4.1 (J >= 0): PROVED for every 0 <= tau <= 1/2 and L > 0 (`UCJ.lemma41`, `r16/lean/enc/UCJ.lean`). The mixed
  partial of log h(I(x,w)) is <= 0 on (0,1)^2 (`Q_nonpos`), from the one-variable bound -u a'' >= (1+u) a' for a = log h on
  (0,1/2) (`Nlem`, with u log^2(1/u) <= 4/e^2 and w e^-w <= 1/e) and the factor inequality ABC >= tau (`ABC_ge`, `zc_le`);
  the two interval integrals are replaced by two mean-value monotonicity steps (`P_anti`, `logdiff_anti`), which give
  h(I(x,y))^2 >= h(I(x,x)) h(I(y,y)) (`logconc`). The manuscript's tau lies in (0, 1/2] for r in [0.6909, 0.691]
  (`UCJ2.tau_bounds`), and E_K J >= 0 for every finite CIID coupling (`UCJ2.EKJ_nonneg`).
- Lemma 4.2 (local lemmas): PROVED given (I2)-(I4): (a) `local_a`, `ekj_eq`; (b), (c) `kernel_int`, `jensen_sq`;
  (d) `local_d`, `cov_cs`; (e) `local_e` (`UCRedAlg.lean`, `UCRedLocal.lean`); the sign of (a): g >= 0 once EF >= 0, from Lemma 4.1
  (`UCJ2.gap_nonneg`). For the law of Q_i with the sign coupling of Lemma 5.1: EF = U + qL t^2 - 2se >= 0 from F >= 0 on the square ((I1) R >= 0
  with (I2); `UCGap.EF_nonneg`, `F_nonneg_I12`); the coupling is a CIID coupling of that law (`copy_marg`, `V_ciid`), so
  E_K J = V - L E[t_Z^2] >= 0 (`EKJ_coord`) and t^2 <= E[t_Z^2] (Jensen): every coordinate gap of Lemma 5.1 is >= 0
  (`UCGap.coord_gap`, `r16/lean/enc/UCGap.lean`).
- Lemma 4.3 (signed moment): PROVED given (I1) (`signed`).
- Lemma 4.4 (product reduction): PROVED (`Gfun_concave`, `prod_sqrt_ineq`, `prodred`; `UCConcave.lean`, `UCConcave2.lean`).
  The one-variable inequality h(t^2) >= (809/500) t h(t) of the appendix: PENDING.
- Lemma 5.1 (budgets): PROVED for every product-closed family and every coordinate order. sum_i U_i <= H
  (`UCProto.lemma51_i`, `sumU_le_log_card`, `UCProfile.sumU_le_any_order`) and sum_i V_i <= H under the sign coupling
  (`UCCouple.sumV_le_log_card`, `lemma51_ii`, `UCCouple2.sumV_le_any_order`). The coupling is built coordinate by coordinate
  (`UCCouple.lean`): each copy has the law of A (`copy_law`); averaging the sign, the product bit is 1 with probability
  I(Q1, Q2) (`stepC_and`); given the earlier signs the pair weight factors into two equal single-copy weights, the CIID
  structure (`Wc_ciid`). With H = sum_i e_i (`ent_chain_coords`): sum_i g_i + 2 sum_i (s_i - m) e_i <= 0 (`budget41`). The
  fibre inequality, fibre form: for each prefix value a the conditioned family is product-closed, and if its gaps g_i are
  >= 0 (Lemma 4.2 (a)), sum over the later coordinates of (s_i - m) e_i <= 0; also its weighted average over the fibres
  (`fibre_ineq`, `fibre_avg`, `UCCouple2.lean`). The gap hypothesis is removed (`UCGap.fibre_ineq_uncond`, `fibre_ineq_I12`; s_i = P(A_i = 1)
  in the fibre, `sQ_eq`). Fibre identification (`UCFibre.lean`): the law given A_S = a is uniform on the fibre (`cond_unif`),
  its Q_i are those of A (`Q_cond`), its abundance is p_i(a) (`sQ_cond`), and sum_a P(a)(s_i(a) - m) e_i(a) =
  E[(p_i - m) h(Q_i)] (`fibre_whole`); hence the sum over the coordinates after S of E[(p_i - m) h(Q_i)] is <= 0 for every
  union-closed family (`UCFibre.lemma51_fibre`, S = the first coordinates of the order).
- Lemma 5.2 (subset profile): (ii) PROVED (`UCBeta.lemma52_ii`, integration by parts with the density t^(-beta-1));
  (iii) PROVED with N ~ Bin(d, 1 - a0) and the average over orders (`UCProfile.lemma52_iii`, `avg_orders`, `tail_swap`,
  `bin_mean`); (i) PROVED for every set function (f(T) = H(A_T)): delta has derivative delta' (`UCSubset.hasDerivAt_delta`, the subset
  expansion differentiated term by term) and C_H(t) = delta(t) - t delta'(t) (`UCSubset.lemma52_i`, insert/erase double counting).
- Lemma 6.1 (Cauchy-Schwarz for removed coordinates): PROVED, finite form (`UCReduction.lemma61`, `UCRedL61.lean`).
- Theorem 6.2 (shared budget): (a) PROVED in every order: H = sum_i e_i = log |F|, sum_i U_i <= H, sum_i V_i <= H and
  sum_i beta_i <= 2 eps H (`UCCouple2.thm62a`); (b), (d) the averaging identities PROVED (`avg_orders`, `tail_swap`);
  (d) the per-realisation inequality (13.1) PROVED for a prefix order S = [0, N), G \ S = [N, g), T = [g, n), every g <= n,
  given (I8) and the fibre inequality: sum_{G\S} [E(Q_i - m) h(Q_i) - C Rbar_i] - kappa TC(A_{G\S} | A_S)
  + sum_T [(E sqrt(Q_i h(Q_i)))^2 - m e_i] <= 0 (`UCThm62d.real13_1`, `UCThm62d2.real13_1_tc`, with
  `UCThm62d2.tc_identity_g` for the block [N, g)); for the uniform law on a union-closed family the fibre inequality is
  discharged by `UCFibre.lemma51_fibre` (`real13_1_uc`, `real13_1_tc_uc`; F >= 0 on the square enters as hypothesis; the planted red copies `UCThm62d_red`, `UCThm62d2_red` fail, build lines in `r16/lean/enc/lean_enc.log`);
  the average of its G-side over (pi, Theta, N) PROVED at the set-function level (f(T) = H(A_T), f(empty) = 0): at fixed Theta = t, E_S [sum_{G\S} (-D e_i + b_m m) - kappa TC(A_{G\S}|A_S)] = (b_m m d - D H_G) t + D delta(t) - kappa (delta(t) - t delta'(t)) (`UCThm62d3.avg_fixed`, with E|S| = d(1 - t) `ES_card`), and over Theta with density K t^(-beta-1) on [a0, 1] it equals (b_m m d - D H_G) eta - (kappa - D)/(1 - b0) delta(a0) (`UCThm62d4.avg_theta`, via Lemma 5.2 (ii)); `lin_part` turns b_m m d - D H_G into t0 H_G - (t0 + D) Delta H; red copies `UCThm62d3_red`, `UCThm62d4_red` fail. The coupling (c) PROVED: for pi a uniform order of the d coordinates and N ~ Bin(d, 1 - t) independent, the prefix S = {pi 0, ..., pi (N-1)} has the product law P(S = T) = (1-t)^|T| t^(d-|T|) (`UCPrefixLaw.prefix_law_joint`; the number of orders with n-prefix T is 0 unless |T| = n and is constant on each layer by the permutation action, `c_map`, `exists_perm`, `c_val`), so E_{pi,N} Phi(S) = sum_T w(T, t) Phi(T) (`avg_prefix`) and `avg_fixed` holds with a random order in place of the assumed product law (`avg_fixed_orders`); the red copy `UCPrefixLaw_red` (prefix of length n + 1) fails. Input (b), PREFIX ORDER -> EVERY ORDER, PROVED (12 Dec 2026, `r16/lean/enc/UCOrder.lean`): for an order sigma the reordered vector (omega(sigma 0), ..., omega(sigma(n-1))) has law p(nu o sigma^-1); H of its first g coordinates is f(S(g, sigma)) and H(A_{sigma i'} | first N) = f(S(N, sigma) + i) - f(S(N, sigma)) (`ent_pre`, `cond_tr`), so its conditional total correlation is the set function of the prefixes (`TCg_order`); the reordered union-closed family is union-closed with the reordered uniform law (`unif_image`), so (13.1) holds for EVERY order with the kappa-term written in f (`real13_1_tc_order`), for G = all coordinates it contains Phi(S(N, sigma)) exactly (`real13_1_phi_order`), and averaged over a uniform order and N ~ Bin(n, 1 - t): E_{sigma,N}[sum_{k>=N} a_k + D (f G - f S) - b_m (n - |S|)] + (b_m n - D f G) t + D delta(t) - kappa (delta(t) - t delta'(t)) <= 0 (`avg_order_13_1`); the red copy `UCOrder_red` (g-prefix claimed to carry H of the (g+1)-prefix) fails. The bracket average PROVED (G = all coordinates): with sigma'_k = E(Q_k - m)h(Q_k) + D e_k - b_m m, each a_k term is >= -D e_k + b_m m - [C Rbar_k - sigma'_k]_+, so per realisation sum_{G\S} a_k + D (H_G - H_S) - b_m m |G\S| >= -sum_{k in G} [C Rbar_k - sigma'_k]_+ (`UCBracket.real_bracket`, chain rule `chain_Ico`), and averaged over the order and N ~ Bin(n, 1 - t): (b_m m n - D H_G) t + D delta(t) - kappa (delta(t) - t delta'(t)) <= E_pi sum_{k in G} [C Rbar_k - sigma'_k]_+ (`UCBracket.avg_bracket`; red copy `UCBracket_red`, the bracket with the wrong sign, fails). The T side and the Theta-integration PROVED (12 Dec 2026, `r16/lean/enc/UCTheta.lean`, `UCTside.lean`): the Theta density K t^(-beta-1) has mass 1 on [a0, 1] (`UCTheta.mass_one`), so a fixed-Theta bound lin(t) <= B with B constant in t integrates to (b_m m d - D H_G) eta - (kappa - D)/(1 - b0) delta(a0) <= B (`UCTheta.theta_bracket`); with G = [0, g) and T = [g, n), the compatible orders are the orders tau of G extended by the identity on T (`UCTside.extG`, via Perm.extendDomain), whose N-prefix is the image of the N-prefix of tau (`S_ext`), so per realisation Phi_G(S) + sum_{k in T} t_k <= sum_{k in G} [C Rbar_k - sigma'_k]_+ (`real_T`, t_k = (E sqrt(Q_k h(Q_k)))^2 - m e_k), averaged at fixed Theta (`avg_T`) and over Theta: (b_m m g - D H_G) eta - W delta_G(a0) + E_tau sum_{k in T} t_k <= E_tau sum_{k in G} [C Rbar_k - sigma'_k]_+ (`UCTside.thm62d_T`); red copies `UCTheta_red` (mass 2) and `UCTside_red` (brackets dropped) fail. So Theorem 6.2 (d) and the averaging in (e) are in Lean with exactly two named hypotheses: (I8) for the conditional laws (S4 of Sadhu-Ursin) and the F-kernel inequality on the box (N8 (d), being certified chunk by chunk). Not yet in Lean for (e)-(g): the bound delta(a0) <= (a0 - 1/2) Delta H + (1/2) E sum |x| (from the proof of SU Lemma 6.1), the U-budget collection (f) and the final step (g); (c) PROVED per coordinate of G \ S given (I8) for the conditional laws (`UCThm62c.thm62c_coord`:
  E[(p_i - m) h(Q_i)] >= E[(Q_i - m) h(Q_i)] - kappa (E h(p_i) - e_i) - C Rbar_i, with p_i = E[Q_i | A_S], `xbar_eq`, `cov_agg`);
  (c) summed over G \ S PROVED: E h(p_i) = H(A_i | A_S) (`UCThm62c2.Eh_pN`), the prefix chain rule (`ent_pre_chain`), the identity
  sum_{G\S} (E h(p_i) - e_i) = TC(A_{G\S} | A_S) (`tc_identity`; TC = sum_{G\S} H(A_i | A_S) - (H(A) - H(A_S))) and the summed
  bound with kappa TC (`thm62c_sum`); the T coordinates via Lemma 6.1 PROVED: E[(p_i - m) h(Q_i)] >= (E sqrt(Q_i h(Q_i)))^2 - m e_i
  (`UCThm62c3.t_coord`; S = a prefix, the fibres of A_S as the blocks of Lemma 6.1); (e), (f) PROVED per coordinate
  (`jb_collect_G`, `jb_collect_T`, `jb_close`).
- Input (I8) (covariance input, Sadhu-Ursin S4): the step from every finite law to the pointwise two-variable form PROVED
  (`UCI8.I8_of_pw`: if for every a in (0, 1) some slope lam gives (x - a + kappa) h(x) - C R(x) <= kappa h(a) + lam (x - a) on [0, 1],
  then (I8) holds for every finite law; means 0 and 1 are point masses); the C2 and C3/C4 certificate forms reduce to it (`pw_of_Gcov`,
  `pw_of_KL`); R = F(r, .)/(qL) >= 0 follows from N8 (d) (`Rr_nonneg`); Theorem 6.2 (d)-(e) with (I8) replaced by the pointwise form
  builds (`UCTside.thm62d_T_pw`), so 6.2 (d) assumes exactly N8 (d) and the pointwise inequality. Checks C3/C4 (means a in [2/3, 1)) PROVED (`UCPW34.kl_c34`:
  a 105-box certificate checked by the kernel with Taylor log enclosures, `c3_ok`, plus the analytic C4 and x >= 1 - a parts; `UCPW34b.pw_c34_Rr` gives PW(a));
  red copies fail. Check C1 (means a in (0, 1/12]) PROVED (`UCPW1.kl_c1`: tangent line of the concave x -> (x - a + kappa) h(x); concavity from
  k(x) = 2x(1-x)(log(1-x) - log x) - x <= 23/75, `kx_bound`, a 53-box kernel certificate on [1/64, 1/2] plus analytic ends; `UCPW1.pw_c134_Rr`
  gives PW(a) for a in (0, 1/12] or [2/3, 1)); red copy (bound 3/10 < max k) fails at the check, which the kernel evaluates to false.
  The scalar side of check C2 PROVED (`UCHypSC.e369_hypSC`, r16/lean/enc/narrow: the e369 root r of fr exists in
  [6909077387254067/10^16, 863634673406761/(1.25 10^15)] (sign change from kernel-checked Taylor log enclosures, then the
  intermediate value theorem, `root_exists`), and for every scalar record S passing the kernel check `brOk`, Hyp S holds at r
  (bounds on r, delta^2, L = log 2 and qL), with phi(delta^2, log 2, r) = 1, |delta| <= 1, delta^2 <= 1/2 and q log 2 = (1 - r) log(1 + r));
  red copy (fr(b) > 0 by the fr(a) proof; a record whose interval excludes the root) fails, 2 errors.
  PENDING: check C2 (1/12 < a < 2/3) in Lean: the 100 box files of its certificate (certified by two programs). Red copy (kappa/2 in the conclusion) fails.
- Theorem JB (e), the delta(a0) bound: PROVED (`UCDelta2.delta_bound`: delta(t) <= (t - 1/2)(f(G) - d e*) + (1/2) E_pi sum_j |x_j^pi|
  for every t in [0, 1] and every e*, with x_j^pi the prefix increment of the order pi minus e*; `delta_eq`, `UCDelta.delta_core`);
  red copies (1/4 in place of 1/2) fail. Paper proof: `r16/ROUND16.md`, step 36.
- Theorem JB (f)-(g), the collection and the contradiction: PROVED as finite algebra (`UCJBfg.collect_f`, `fg_one`,
  `jb_g_avg`) with (P_G), (P_T), the U-budget, sum beta <= 2 eps H and N5 as named hypotheses; red copy (N5 margin made
  non-strict, `UCJBfg_red2`) fails at the final arithmetic step.
  PENDING: the glue from the Lean output of (d)-(e) to its averaged hypothesis. Paper proof: `r16/ROUND16.md`, step 37.
- Lemma 7.1 (removed side): PROVED in part (`lemT_Lt2`, `entropy_jensen`, `n4_small`); the rest PENDING.
- Lemma 7.2 (exact form of F): (i) PROVED on [0, 1] including u = 1 (`lam_series`, `cc_sum`); (ii) PROVED (`hdiff_series`,
  `F_series`); (iii) PROVED (`EF_series`); (iv) the inequality PROVED for finite laws (`EF_lower`, with `nu_series` and a
  weighted Cauchy-Schwarz `cs_weighted`; `UCSeries.lean`, `UCSeries2.lean`), its equality case not needed; (v)-(vii)
  PENDING.
- Lemma 7.3 (linear program): PROVED given its data (`lp_bound`), with the box and certificate steps (`n8_branch` etc.).
- Lemmas 7.4-7.6 (earlier relaxation, moment cuts, no Jensen step): PENDING.
- Inputs (I1)-(I9): ASSUMED (two programs; Appendix A reductions not in Lean).
- Finite inequalities: constants PROVED (`UCEnc.constants_root`); N5 and N4 for e <= 1/200 PROVED; N2 checked by the kernel,
  soundness PROVED, validity of the enclosure tree PENDING; N8 (a)-(c) PROVED, (d) PENDING (one declaration per branch; chunks 0-1 of 37 checked by the kernel, 300 of 5,480 branches); N4 box certificates PENDING.
- Assembly into one theorem: PENDING.

## Not yet done

- Outside review: none yet. A paper is in preparation.
- Lemmas 6.6 and 6.7 (22 November) have been read by one internal referee (VALID WITH FIXES, all applied), not yet by a
  second.
- Lean 4 (12 December 2026): the scalar layer (N5 and the analytic part of N4 in exact rationals; Gamma0 and m enter
  as hypotheses with rational enclosures from Program A), files `r16/lean/UCScalar_e368.lean` and `UCScalar_e369.lean`;
  and N8 parts (a) coverage of [S0, 1] x [0, 1] by the 685 certificate boxes, (b) all eight branches and (c) the scalar
  bound per branch, theorem `UCN8e369.n8_abc` in `r16/lean/UCN8_e369.lean` (data checked by the kernel with
  `decide +kernel` in core Lean, `UCN8Data_e369.lean`; standard axioms only; the planted red copy fails; build lines in
  `r16/lean/lean_build_n8_e369.log`; generator `r16/lean/gen_lean_n8.py`). The real constants P, M, b_m m, d0 e*, q ln 2
  and m enter as hypotheses with Program A's rational enclosures.
  N2 (12 December 2026, later): the eight minorants a phi + b h + c x + d <= sqrt(x h) are checked as linear forms over
  one shared dyadic enclosure tree of (h, phi, omega, x h, h(rx), sqrt(x h)) on [0, 1] by the kernel (`decide +kernel`
  on core-Lean data; theorem `UCBoxe369.n2_ok` in `r16/lean/box/UCBoxN2_e369.lean`, on `UCBoxCore_e369`, the 16 table
  pieces `UCBoxTab_e369_*` and `UCBoxTable_e369`; standard axioms only; the planted red copy with d + 1/100 fails; build
  lines in `r16/lean/box/lean_build_box_e369.log`; generator `r16/gen_lean_box.py`). The soundness of that checker over
  the reals is also proved in Lean (`r16/lean/box/UCBoxSound_e369.lean`, Mathlib, standard axioms; generator
  `r16/gen_lean_box_sound.py`): if the tree encloses the six functions correctly, every form that passes is >= 0 on its
  interval. The theorem joining the two for N2 over the reals (`n2_real`) builds after the N8 (d) files.
  Constants (12 December 2026, later): every real constant that the Lean layers above take as a hypothesis is proved in
  Lean to lie in its rational enclosure, written out as a formula in the root r (theorem `UCEnc.constants_root` in
  `r16/lean/enc/UCEncAll.lean`, Mathlib, standard axioms only): K1, K2P, K2M, K3, K4, K5 (the hypothesis `KR.ok` of the box
  layer), Gamma0 and m (scalar layer), and P, M, b_m m, d0 e*, q ln 2, m (N8 (a)-(c)). The root r of (1.1) in [RL, RH] is
  enclosed to width 8.3e-42 by the intermediate value theorem and a proof that froot is strictly decreasing there
  (`UCEncR.lean`); log comes from Mathlib's Taylor bound for log(1-x), exp from `Real.exp_bound` with squaring; a reflective
  interval evaluator with one soundness theorem (`UCEncEval.lean`) turns one kernel `decide` per constant into a real
  enclosure (`UCEncK.lean`, `UCEncK2.lean`, `UCEncK3.lean`, `UCEncKR.lean`). The planted red copies fail (build lines in
  `r16/lean/enc/lean_enc.log`; generators `r16/lean/enc/gen_enc_*.py`, each with a second evaluation in python-flint).
  Also in Lean (12 December 2026, later): the algebra and finite-inequality steps of the analytic reduction, each a
  named theorem whose hypotheses are exactly the facts the written proof uses at that step (the inputs (I1)-(I9) and
  Lemma 7.2 enter as hypotheses; `r16/lean/enc/UCRedL61.lean`, `UCRedAlg.lean`, `UCRedLocal.lean`, `UCRedJensen.lean`;
  Mathlib, standard axioms only; the planted red copies `UCRedAlg_red`, `UCRedLocal_red`, `UCRedJensen_red` fail; build
  lines in `r16/lean/enc/lean_enc.log`): Lemma 6.1 in finite form (`UCReduction.lemma61`); the identities of Section 2
  (`const_ids`); Lemma 4.3 (`signed`); Lemma 4.2 (a) (`local_a`, and `ekj_eq` for a finite coupling), the integration
  of the kernel inequalities against a finite law used in (b) and (c) (`kernel_int`, `jensen_sq`), (d) (`local_d`, with
  the covariance step `cov_cs`) and (e) (`local_e`); Lemma 7.3 (`lp_bound`); the box, branch and dual-certificate steps
  that turn (N8) into (P1) (`branch_xpos`, `branch_xneg`, `bracket_on`, `bracket_off`, `dm_pos`, `dm_neg`,
  `branch_bound`, `cert_expect`, `cert_corner`, `n8_branch`); in Lemma 7.1 the bound L t^2 <= 98/25 e^2 + 25/2 g_lo and
  e <= h(s) (`lemT_Lt2`, `entropy_jensen`); the analytic part of (N4) for e <= 1/200 (`n4_small`, `n4_small_neg`); and
  steps (e) and (f) of Theorem 6.2 per coordinate (`jb_collect_G`, `jb_collect_T`, `jb_close`).
  Also in Lean (12 December 2026, later): Lemma 4.4, the concavity of G(u) = e^u h(e^-u) on [0, inf)
  (`UCReduction.Gfun_concave`, from G'(u) = -e^u log(1 - e^-u) and Mathlib's `AntitoneOn.concaveOn_of_deriv`), its midpoint
  form (`Gfun_midpoint`), the inequality y h(x) + x h(y) <= 2 sqrt(xy) h(sqrt(xy)) on (0,1]^2 (`prod_sqrt_ineq`) and the step
  from h(t^2) >= c t h(t) on [0,1] to h(xy) >= (c/2)(y h(x) + x h(y)) (`prodred`) (`r16/lean/enc/UCConcave.lean`,
  `UCConcave2.lean`); and a small self-contained finite Shannon entropy library written for the entropy steps of this proof (`r16/lean/enc/UCEntropy.lean`,
  `UCEntropy2.lean`; natural logarithms via `Real.negMulLog`): entropy and conditional entropy of random variables on a
  finite probability space, nonnegativity, the chain rule H(X,Y) = H(X) + H(Y|X), conditioning on a coarser variable can
  only raise conditional entropy (hence H(Y|X,Z) <= H(Y|X) <= H(Y)), subadditivity, the support bound H(X) <= log |S|,
  the binary form H(Y|X) = E h(P(Y = 1 | X)), invariance under relabelling, data processing, the n-step chain rule over
  prefixes, and H = log |Omega| for the uniform law. Standard axioms only; the planted red copies `UCEntropy_red` and
  `UCConcave_red` fail. These files are not the first Lean entropy library: the PFR formalisation project
  (github.com/teorth/pfr) already has a much fuller development of Shannon entropy in Lean 4 (chain rule, conditional
  entropy, submodularity and more); we did not import it, to keep the build small, and our files cover only what this proof uses.
  Also in Lean (12 December 2026, later): Lemma 5.1 (first inequality, every order), Lemma 5.2 (ii) and (iii), the
  averaging over orders, and Lemma 7.2 (i)-(iv) (`UCProto.lean`, `UCProto2.lean`, `UCProfile.lean`, `UCBeta.lean`,
  `UCSeries.lean`, `UCSeries2.lean`; red copies fail). What is and is not in Lean, lemma by lemma: section
  "Lean status, lemma by lemma" above.

## Authorship and the role of AI

Author and maintainer: Arhan Canli (Quantavane, https://quantavane.com), who takes responsibility for the results.

The arguments, the certificates, the checkers and these documents were written and carried out by AI agents (Claude,
by Anthropic) working for Quantavane under Arhan Canli's direction. Programs described as written separately share no
code but were written with the same AI system. No mathematician outside Quantavane has reviewed this repository; the
proofs can be read and checked, and the computations rerun with the programs here or with your own.

## Licence

Documents, parameter files, logs and text are under CC BY 4.0 (`LICENSE`); the code is under the MIT licence
(`LICENSE-CODE`).

## How to cite

Please cite as: Arhan Canli, *Union-closed families: c_UC ≥ c* + 3.6·10⁻⁴*,
https://github.com/arhancanli/quantavane-union-closed (2026), together with Sadhu–Ursin and Costa–Sadhu.

```bibtex
@misc{quantavane-union-closed,
  author       = {Canli, Arhan},
  title        = {Union-closed families: {$c_{\mathrm{UC}} \ge c^* + 3.6 \cdot 10^{-4}$}, a barrier for the method, and unions of translates},
  year         = {2026},
  howpublished = {\url{https://github.com/arhancanli/quantavane-union-closed}},
  note         = {Quantavane; CC BY 4.0; code MIT}
}
```

[CITATION.cff](CITATION.cff) gives the same reference for GitHub's "Cite this repository" button.

Known uses of this work are listed in [USED_BY.md](USED_BY.md). If you use it, please open an issue or a pull request
with a link so that yours can be added.
