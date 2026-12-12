import UCThm62d
import UCThm62c2

/-! UCThm62d2 (D2 step 30, 12 Dec 2026; hand-written): Theorem 6.2 (13.1) per realisation with the total-correlation
term, for every block G \ S = [N, g) with g ≤ n (step 28's `tc_identity` was the case g = n).
  * `tc_identity_g`: Σ_{k∈[N,g)} (E h(p_k) - e_k) = TCg n N g p
       := Σ_{k∈[N,g)} H(A_k | A_S) - (H(A_<g) - H(A_<N))   (conditional total correlation of A_[N,g) given A_S);
  * `real13_1_tc`: Σ_{G\S} [E(Q-m)h(Q) - C E R(Q)] - κ TC(A_{G\S} | A_S) + Σ_T [(E sqrt(Q h(Q)))^2 - m e_k] ≤ 0,
    given the fibre inequality; `real13_1_tc_uc` discharges it for the uniform law on a union-closed family.
Still assumed (named): (I8) for the conditional laws (S4); F ≥ 0 on the box (N8 (d), hF); the average over (π, Θ, N). -/

open Real Finset

namespace UCThm62d2
open UCEntropy UCProto UCCouple UCGap UCFibre UCThm62c UCThm62c2 UCThm62d

/-- conditional total correlation of the block A_[N,g) given A_S, S = [0,N). -/
noncomputable def TCg (n N g : ℕ) (p : (Fin n → Bool) → ℝ) : ℝ :=
  ∑ k ∈ Ico N g, condEnt p (co n k) (pre n N) - (ent p (pre n g) - ent p (pre n N))

theorem TCg_full (n N : ℕ) (p : (Fin n → Bool) → ℝ) : TCg n N n p = TC n N p := rfl

/-- the κ-bracket of coordinate k: E h(p_k) - e_k. -/
noncomputable def eT (n : ℕ) (p : (Fin n → Bool) → ℝ) (N k : ℕ) : ℝ :=
  ∑ a : Fin N → Bool, law p (pre n N) a * binEntropy (pN n p N k a) - condEnt p (co n k) (pre n k)

/-- the rest of the G \ S summand: E(Q-m)h(Q) - C E R(Q). -/
noncomputable def aT (n : ℕ) (p : (Fin n → Bool) → ℝ) (C : ℝ) (R : ℝ → ℝ) (m : ℝ) (k : ℕ) : ℝ :=
  ∑ b : Fin k → Bool, law p (pre n k) b * (Q n p k b - m) * binEntropy (Q n p k b)
    - C * ∑ b : Fin k → Bool, law p (pre n k) b * R (Q n p k b)

theorem eT_eq (n : ℕ) (p : (Fin n → Bool) → ℝ) (N k : ℕ) :
    eT n p N k = condEnt p (co n k) (pre n N) - condEnt p (co n k) (pre n k) := by
  unfold eT; rw [Eh_pN n N k p]

theorem tc_identity_g {n N g : ℕ} (hNg : N ≤ g) {p : (Fin n → Bool) → ℝ} (hp : ∀ ω, 0 ≤ p ω)
    (hp1 : ∑ ω, p ω = 1) : ∑ k ∈ Ico N g, eT n p N k = TCg n N g p := by
  have hc : ∑ k ∈ Ico N g, eT n p N k
      = ∑ k ∈ Ico N g, (condEnt p (co n k) (pre n N) - condEnt p (co n k) (pre n k)) :=
    sum_congr rfl (fun k _ => eT_eq n p N k)
  have hs : ∑ k ∈ Ico N g, condEnt p (co n k) (pre n k)
      = ∑ k ∈ range g, condEnt p (co n k) (pre n k) - ∑ k ∈ range N, condEnt p (co n k) (pre n k) :=
    sum_Ico_eq_sub _ hNg
  rw [hc, sum_sub_distrib, hs, ← ent_pre_chain n hp hp1 g, ← ent_pre_chain n hp hp1 N]
  unfold TCg; ring

theorem gs_split (n : ℕ) (p : (Fin n → Bool) → ℝ) (N : ℕ) (κ C : ℝ) (R : ℝ → ℝ) (m : ℝ) (k : ℕ) :
    gsT n p N κ C R m k = aT n p C R m k - κ * eT n p N k := by
  unfold gsT aT eT; ring

theorem gs_sum (n : ℕ) (p : (Fin n → Bool) → ℝ) (N g : ℕ) (κ C : ℝ) (R : ℝ → ℝ) (m : ℝ) :
    ∑ k ∈ Ico N g, gsT n p N κ C R m k
      = ∑ k ∈ Ico N g, aT n p C R m k - κ * ∑ k ∈ Ico N g, eT n p N k := by
  rw [mul_sum, ← sum_sub_distrib]
  exact sum_congr rfl (fun k _ => gs_split n p N κ C R m k)

/-- (13.1) per realisation with the total-correlation term, prefix order, every g ≤ n. -/
theorem real13_1_tc {n N g : ℕ} (hNg : N ≤ g) (hgn : g ≤ n) (p : (Fin n → Bool) → ℝ) (hp : ∀ ω, 0 ≤ p ω)
    (hp1 : ∑ ω, p ω = 1) {κ C : ℝ} {R : ℝ → ℝ} (hI8 : I8 κ C R) (m : ℝ)
    (hfib : ∑ k ∈ Ico N n, fibT n p N m k ≤ 0) :
    ∑ k ∈ Ico N g, aT n p C R m k - κ * TCg n N g p + ∑ k ∈ Ico g n, tT n p m k ≤ 0 := by
  have h := real13_1 hNg hgn p hp hp1 hI8 m hfib
  rw [gs_sum n p N g κ C R m, tc_identity_g hNg hp hp1] at h
  exact h

theorem real13_1_tc_uc {n N g : ℕ} (hNg : N ≤ g) (hgn : g ≤ n) (S : Finset (Fin n → Bool)) (hS : S.Nonempty)
    (hcl : ∀ a ∈ S, ∀ b ∈ S, (fun i => a i && b i) ∈ S) {δ : ℝ} (hδ0 : -1 ≤ δ) (hδ1 : δ ≤ 1) (hτ : δ ^ 2 ≤ 1 / 2)
    {L : ℝ} (hL : 0 < L) (q m : ℝ) (hq : 0 ≤ q) (hm : 1 + q = 2 * m)
    (hF : ∀ x y : ℝ, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
      0 ≤ binEntropy (x * y) + q * L * UCJ.phi (δ ^ 2) L x * UCJ.phi (δ ^ 2) L y - y * binEntropy x - x * binEntropy y)
    (hp : ∀ ω, 0 ≤ unif S ω) (hp1 : ∑ ω, unif S ω = 1) {κ C : ℝ} {R : ℝ → ℝ} (hI8 : I8 κ C R) :
    ∑ k ∈ Ico N g, aT n (unif S) C R m k - κ * TCg n N g (unif S) + ∑ k ∈ Ico g n, tT n (unif S) m k ≤ 0 :=
  real13_1_tc hNg hgn (unif S) hp hp1 hI8 m
    (show ∑ k ∈ Ico N n, fibT n (unif S) N m k ≤ 0 from
      lemma51_fibre n N (le_trans hNg hgn) S hS hcl hδ0 hδ1 hτ hL q m hq hm hF)

end UCThm62d2

#print axioms UCThm62d2.tc_identity_g
#print axioms UCThm62d2.real13_1_tc
#print axioms UCThm62d2.real13_1_tc_uc
