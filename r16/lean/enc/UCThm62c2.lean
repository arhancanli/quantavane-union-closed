import UCThm62c

/-! UCThm62c2 (D2 step 28, 12 Dec 2026; hand-written): Theorem 6.2 (c), the sum over G \ S.
S = the first N coordinates (prefix-first order), G \ S = coordinates N..n-1.
* `Eh_pN`: E h(p_k) = H(A_k | A_S) (the fibre law of A_k given A_S is Bernoulli(p_k)).
* `ent_pre_chain`: H(A_<N) = ∑_{k<N} e_k (chain rule along the prefix; e_k = H(A_k | A_<k)).
* `TC`: TC(A_{G\S} | A_S) = ∑_{k ∈ G\S} H(A_k | A_S) - H(A_{G\S} | A_S), with H(A_{G\S} | A_S) = H(A) - H(A_S).
* `tc_identity`: ∑_{k ∈ G\S} (E h(p_k) - e_k) = TC(A_{G\S} | A_S).
* `thm62c_sum`: summing `thm62c_coord` over G \ S, given (I8):
    ∑_{G\S} E[(p_k - m) h(Q_k)] ≥ ∑_{G\S} E[(Q_k - m) h(Q_k)] - κ TC(A_{G\S} | A_S) - C ∑_{G\S} E R(Q_k). -/

open Real Finset

namespace UCThm62c2
open UCEntropy UCProto UCCouple UCGap UCFibre UCThm62c

lemma Eh_pN (n N k : ℕ) (p : (Fin n → Bool) → ℝ) :
    ∑ a : Fin N → Bool, law p (pre n N) a * binEntropy (pN n p N k a) = condEnt p (co n k) (pre n N) :=
  (condEnt_eq_of_prob p (co n k) (pre n N) (pN n p N k) (fun a _ => rfl)).symm

lemma ent_pre_chain (n : ℕ) {p : (Fin n → Bool) → ℝ} (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1) (N : ℕ) :
    ent p (pre n N) = ∑ k ∈ range N, condEnt p (co n k) (pre n k) :=
  chain_telescope hp hp1 (fun k => Fin k → Bool) (fun k ω => pre n k ω) (fun k ω => co n k ω)
    (fun k x => Fin.snoc (α := fun _ => Bool) x.1 x.2) (fun k y => (Fin.init y, y (Fin.last k)))
    (fun k ω => pre_snoc n k ω) (fun k ω => pre_init n k ω) (fun ω ω' => pre_zero n _ _) N

/-- conditional total correlation of A_{G\S} given A_S (S = first N coordinates) -/
noncomputable def TC (n N : ℕ) (p : (Fin n → Bool) → ℝ) : ℝ :=
  ∑ k ∈ Ico N n, condEnt p (co n k) (pre n N) - (ent p (pre n n) - ent p (pre n N))

theorem tc_identity {n N : ℕ} (hN : N ≤ n) {p : (Fin n → Bool) → ℝ} (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1) :
    ∑ k ∈ Ico N n, (∑ a : Fin N → Bool, law p (pre n N) a * binEntropy (pN n p N k a) - condEnt p (co n k) (pre n k))
      = TC n N p := by
  simp only [Eh_pN]
  have hs : ∑ k ∈ Ico N n, condEnt p (co n k) (pre n k)
      = ∑ k ∈ range n, condEnt p (co n k) (pre n k) - ∑ k ∈ range N, condEnt p (co n k) (pre n k) :=
    sum_Ico_eq_sub _ hN
  rw [sum_sub_distrib, hs, ← ent_pre_chain n hp hp1 n, ← ent_pre_chain n hp hp1 N]
  unfold TC; ring

lemma sum_lin {s : Finset ℕ} (A X B D : ℕ → ℝ) (κ C : ℝ) (h : ∀ k ∈ s, A k - κ * X k - C * B k ≤ D k) :
    ∑ k ∈ s, A k - κ * ∑ k ∈ s, X k - C * ∑ k ∈ s, B k ≤ ∑ k ∈ s, D k := by
  have hs := sum_le_sum h
  rw [sum_sub_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum] at hs
  exact hs

theorem thm62c_sum {n N : ℕ} (hN : N ≤ n) (p : (Fin n → Bool) → ℝ) (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1)
    {κ C : ℝ} {R : ℝ → ℝ} (hI8 : I8 κ C R) (m : ℝ) :
    ∑ k ∈ Ico N n, ∑ b : Fin k → Bool, law p (pre n k) b * (Q n p k b - m) * binEntropy (Q n p k b)
      - κ * TC n N p
      - C * ∑ k ∈ Ico N n, ∑ b : Fin k → Bool, law p (pre n k) b * R (Q n p k b)
      ≤ ∑ k ∈ Ico N n, ∑ b : Fin k → Bool, law p (pre n k) b * (pN n p N k (pre k N b) - m) * binEntropy (Q n p k b) := by
  rw [← tc_identity hN hp hp1]
  refine sum_lin _ _ _ _ κ C ?_
  intro k hk
  exact thm62c_coord (mem_Ico.mp hk).1 (mem_Ico.mp hk).2.le p hp hI8 m

end UCThm62c2

#print axioms UCThm62c2.Eh_pN
#print axioms UCThm62c2.ent_pre_chain
#print axioms UCThm62c2.tc_identity
#print axioms UCThm62c2.thm62c_sum
