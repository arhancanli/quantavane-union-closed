import UCThm62c3

/-! UCThm62d (D2 step 29-30, 12 Dec 2026; hand-written): Theorem 6.2, the per-realisation inequality (13.1) for a
prefix order (S = the first N coordinates, G \ S = [N, g), T = [g, n)), assembled from
  * the fibre inequality for the order (S, G \ S, T) (hypothesis `hfib`; for a union-closed uniform law it is
    `UCFibre.lemma51_fibre`, see `real13_1_uc`),
  * Theorem 6.2 (c) per coordinate of G \ S given (I8) (`UCThm62c.thm62c_coord`),
  * the T coordinates via Lemma 6.1 (`UCThm62c3.t_coord`).
Result: 0 ≥ Σ_{G\S} [E(Q-m)h(Q) - κ (E h(p_k) - e_k) - C E R(Q)] + Σ_T [(E sqrt(Q h(Q)))^2 - m e_k].
Step 30: the step-29 version (one `linarith` over the unfolded sums, `sum_le_sum` with implicit summands) ran into the
420 s alarm; the summands are now named definitions (`fibT`, `gsT`, `tT`), every `sum_le_sum` has its type written out,
and the last step is the four-line linear lemma `comb` (no linarith on big terms).
Still assumed (named): (I8) for the conditional laws (S4); F ≥ 0 on the box (N8 (d), hypothesis hF of lemma51_fibre);
the average over (π, Θ, N) with Σ_{G\S}(E h(p_k) - e_k) = TC for g < n (tc_identity is proved for g = n). -/

open Real Finset

namespace UCThm62d
open UCEntropy UCProto UCCouple UCGap UCFibre UCThm62c UCThm62c3

/-- fibre term of coordinate k: E[(p_k - m) h(Q_k)] with p_k = P(A_k = 1 | A_S). -/
noncomputable def fibT (n : ℕ) (p : (Fin n → Bool) → ℝ) (N : ℕ) (m : ℝ) (k : ℕ) : ℝ :=
  ∑ b : Fin k → Bool, law p (pre n k) b * (pN n p N k (pre k N b) - m) * binEntropy (Q n p k b)

/-- the G \ S summand of (13.1). -/
noncomputable def gsT (n : ℕ) (p : (Fin n → Bool) → ℝ) (N : ℕ) (κ C : ℝ) (R : ℝ → ℝ) (m : ℝ) (k : ℕ) : ℝ :=
  ∑ b : Fin k → Bool, law p (pre n k) b * (Q n p k b - m) * binEntropy (Q n p k b)
    - κ * (∑ a : Fin N → Bool, law p (pre n N) a * binEntropy (pN n p N k a) - condEnt p (co n k) (pre n k))
    - C * ∑ b : Fin k → Bool, law p (pre n k) b * R (Q n p k b)

/-- the T summand of (13.1). -/
noncomputable def tT (n : ℕ) (p : (Fin n → Bool) → ℝ) (m : ℝ) (k : ℕ) : ℝ :=
  (∑ b : Fin k → Bool, law p (pre n k) b * Real.sqrt (Q n p k b * binEntropy (Q n p k b))) ^ 2
    - m * condEnt p (co n k) (pre n k)

lemma comb {a b c d e : ℝ} (h1 : a ≤ c) (h2 : b ≤ d) (hs : c + d = e) (hf : e ≤ 0) : a + b ≤ 0 := by
  linarith

theorem gs_le {n N g : ℕ} (hgn : g ≤ n) (p : (Fin n → Bool) → ℝ) (hp : ∀ ω, 0 ≤ p ω)
    {κ C : ℝ} {R : ℝ → ℝ} (hI8 : I8 κ C R) (m : ℝ) :
    ∑ k ∈ Ico N g, gsT n p N κ C R m k ≤ ∑ k ∈ Ico N g, fibT n p N m k := by
  apply Finset.sum_le_sum
  intro k hk
  show gsT n p N κ C R m k ≤ fibT n p N m k
  exact thm62c_coord (n := n) (N := N) (k := k) (mem_Ico.mp hk).1 (le_trans (mem_Ico.mp hk).2.le hgn) p hp hI8 m

theorem t_le {n N g : ℕ} (hNg : N ≤ g) (p : (Fin n → Bool) → ℝ) (hp : ∀ ω, 0 ≤ p ω)
    (hp1 : ∑ ω, p ω = 1) (m : ℝ) :
    ∑ k ∈ Ico g n, tT n p m k ≤ ∑ k ∈ Ico g n, fibT n p N m k := by
  apply Finset.sum_le_sum
  intro k hk
  show tT n p m k ≤ fibT n p N m k
  exact t_coord (n := n) (N := N) (k := k) (le_trans hNg (mem_Ico.mp hk).1) (mem_Ico.mp hk).2.le p hp hp1 m

/-- (13.1) per realisation, prefix order, in named-summand form. -/
theorem real13_1 {n N g : ℕ} (hNg : N ≤ g) (hgn : g ≤ n) (p : (Fin n → Bool) → ℝ) (hp : ∀ ω, 0 ≤ p ω)
    (hp1 : ∑ ω, p ω = 1) {κ C : ℝ} {R : ℝ → ℝ} (hI8 : I8 κ C R) (m : ℝ)
    (hfib : ∑ k ∈ Ico N n, fibT n p N m k ≤ 0) :
    ∑ k ∈ Ico N g, gsT n p N κ C R m k + ∑ k ∈ Ico g n, tT n p m k ≤ 0 :=
  comb (gs_le hgn p hp hI8 m) (t_le hNg p hp hp1 m) (Finset.sum_Ico_consecutive (fibT n p N m) hNg hgn) hfib

/-- The same for the uniform law on a union-closed family, the fibre inequality discharged by `lemma51_fibre`
(its hypothesis hF, F ≥ 0 on [0,1]^2, is the N8 input). -/
theorem real13_1_uc {n N g : ℕ} (hNg : N ≤ g) (hgn : g ≤ n) (S : Finset (Fin n → Bool)) (hS : S.Nonempty)
    (hcl : ∀ a ∈ S, ∀ b ∈ S, (fun i => a i && b i) ∈ S) {δ : ℝ} (hδ0 : -1 ≤ δ) (hδ1 : δ ≤ 1) (hτ : δ ^ 2 ≤ 1 / 2)
    {L : ℝ} (hL : 0 < L) (q m : ℝ) (hq : 0 ≤ q) (hm : 1 + q = 2 * m)
    (hF : ∀ x y : ℝ, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
      0 ≤ binEntropy (x * y) + q * L * UCJ.phi (δ ^ 2) L x * UCJ.phi (δ ^ 2) L y - y * binEntropy x - x * binEntropy y)
    (hp : ∀ ω, 0 ≤ unif S ω) (hp1 : ∑ ω, unif S ω = 1) {κ C : ℝ} {R : ℝ → ℝ} (hI8 : I8 κ C R) :
    ∑ k ∈ Ico N g, gsT n (unif S) N κ C R m k + ∑ k ∈ Ico g n, tT n (unif S) m k ≤ 0 :=
  real13_1 hNg hgn (unif S) hp hp1 hI8 m
    (show ∑ k ∈ Ico N n, fibT n (unif S) N m k ≤ 0 from
      lemma51_fibre n N (le_trans hNg hgn) S hS hcl hδ0 hδ1 hτ hL q m hq hm hF)

end UCThm62d

#print axioms UCThm62d.real13_1
#print axioms UCThm62d.real13_1_uc
