import UCOrder

/-! UCBracket (D2 step 34, 12 Dec 2026; hand-written): Theorem 6.2 (d)-(e), the bracket average of the aT terms
(NOTEBOOK 13.3 (d)-(e); paper proof in r16/ROUND16.md, step 34). For the order-σ law p' = pσ σ p and position k:
  Eqh_k = E[(Q_k - m) h(Q_k)],  Rbar_k = E R(Q_k),  e_k = H(A_k | A_<k),
  sig'_k = Eqh_k + D e_k - bm   (bm = SU's b_m m),   brk_k = max 0 (C Rbar_k - sig'_k).
aT_k = Eqh_k - C Rbar_k ≥ -D e_k + bm - brk_k; the chain rule gives Σ_{[N,n)} e_k = f(univ) - f(S(N,σ)); brk ≥ 0 and
[N,n) ⊆ [0,n). So per realisation (`real_bracket`)
  Σ_{[N,n)} aT_k + D (f univ - f S) - bm (n - |S|) ≥ - Σ_{k<n} brk_k(σ),
and with `UCOrder.avg_order_13_1` (weights 1/n! and Bin(n,1-t), summing to 1), `avg_bracket`:
  (bm n - D f univ) t + D δ(t) - κ (δ(t) - t δ'(t)) ≤ (1/n!) Σ_σ Σ_{k<n} brk_k(σ).
Still assumed (named hypotheses as in avg_order_13_1): (I8) for the conditional laws; the F-kernel inequality hFb (N8 (d)).
Not covered: T coordinates (g < n) and the Θ-integration. -/

open Real Finset

namespace UCBracket
open UCEntropy UCProto UCFibre UCThm62d UCThm62d2 UCSubset UCOrder

noncomputable def Eqh (n : ℕ) (p : (Fin n → Bool) → ℝ) (m : ℝ) (k : ℕ) : ℝ :=
  ∑ b : Fin k → Bool, law p (pre n k) b * (Q n p k b - m) * binEntropy (Q n p k b)

noncomputable def Rbar (n : ℕ) (p : (Fin n → Bool) → ℝ) (R : ℝ → ℝ) (k : ℕ) : ℝ :=
  ∑ b : Fin k → Bool, law p (pre n k) b * R (Q n p k b)

noncomputable def eK (n : ℕ) (p : (Fin n → Bool) → ℝ) (k : ℕ) : ℝ := condEnt p (co n k) (pre n k)

noncomputable def sig' (n : ℕ) (p : (Fin n → Bool) → ℝ) (D bm m : ℝ) (k : ℕ) : ℝ :=
  Eqh n p m k + D * eK n p k - bm

noncomputable def brk (n : ℕ) (p : (Fin n → Bool) → ℝ) (C : ℝ) (R : ℝ → ℝ) (D bm m : ℝ) (k : ℕ) : ℝ :=
  max 0 (C * Rbar n p R k - sig' n p D bm m k)

theorem aT_eq (n : ℕ) (p : (Fin n → Bool) → ℝ) (C : ℝ) (R : ℝ → ℝ) (m : ℝ) (k : ℕ) :
    aT n p C R m k = Eqh n p m k - C * Rbar n p R k := rfl

theorem brk_nonneg (n : ℕ) (p : (Fin n → Bool) → ℝ) (C : ℝ) (R : ℝ → ℝ) (D bm m : ℝ) (k : ℕ) :
    0 ≤ brk n p C R D bm m k := le_max_left _ _

/-- one coordinate: aT_k + D e_k - bm ≥ -[C Rbar_k - sig'_k]_+. -/
theorem coord_bracket (n : ℕ) (p : (Fin n → Bool) → ℝ) (C : ℝ) (R : ℝ → ℝ) (D bm m : ℝ) (k : ℕ) :
    - brk n p C R D bm m k ≤ aT n p C R m k + D * eK n p k - bm := by
  have h := le_max_right 0 (C * Rbar n p R k - sig' n p D bm m k)
  have h2 : brk n p C R D bm m k = max 0 (C * Rbar n p R k - sig' n p D bm m k) := rfl
  have hs : sig' n p D bm m k = Eqh n p m k + D * eK n p k - bm := rfl
  rw [aT_eq]
  linarith

theorem pσ_sum {n : ℕ} (σ : Equiv.Perm (Fin n)) (p : (Fin n → Bool) → ℝ) :
    ∑ ν, pσ σ p ν = ∑ ω, p ω := Fintype.sum_equiv (E σ) _ _ (fun ν => rfl)

theorem chain_Ico {n N : ℕ} (hN : N ≤ n) {p : (Fin n → Bool) → ℝ} (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1) :
    ∑ k ∈ Ico N n, eK n p k = ent p (pre n n) - ent p (pre n N) := by
  rw [UCThm62c2.ent_pre_chain n hp hp1 n, UCThm62c2.ent_pre_chain n hp hp1 N, sum_Ico_eq_sub _ hN]
  rfl

/-- (R): one realisation (σ, N), G = all coordinates. -/
theorem real_bracket {n : ℕ} (σ : Equiv.Perm (Fin n)) {N : ℕ} (hN : N ≤ n) {p : (Fin n → Bool) → ℝ}
    (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1) (C : ℝ) (R : ℝ → ℝ) (D bm m : ℝ) :
    - ∑ k ∈ range n, brk n (pσ σ p) C R D bm m k ≤
      ∑ k ∈ Ico N n, aT n (pσ σ p) C R m k
        + D * (fH p univ - fH p (UCPrefixLaw.S N σ)) - bm * ((n : ℝ) - (UCPrefixLaw.S N σ).card) := by
  have hq : ∀ ν, 0 ≤ pσ σ p ν := fun ν => hp _
  have hq1 : ∑ ν, pσ σ p ν = 1 := by rw [pσ_sum]; exact hp1
  have hfu : fH p univ = ent (pσ σ p) (pre n n) := by rw [ent_pre σ hp n, S_univ]
  have hfS : fH p (UCPrefixLaw.S N σ) = ent (pσ σ p) (pre n N) := (ent_pre σ hp N).symm
  have hcard : ((UCPrefixLaw.S N σ).card : ℝ) = (N : ℝ) := by
    rw [UCPrefixLaw.S_card, min_eq_right hN]
  have hone : ∑ k ∈ Ico N n, (1 : ℝ) = (n : ℝ) - (N : ℝ) := by
    rw [sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one, Nat.cast_sub hN]
  have hch := chain_Ico hN hq hq1
  have hsum : ∑ k ∈ Ico N n, (aT n (pσ σ p) C R m k + D * eK n (pσ σ p) k - bm)
      = ∑ k ∈ Ico N n, aT n (pσ σ p) C R m k + D * ∑ k ∈ Ico N n, eK n (pσ σ p) k
        - bm * ∑ k ∈ Ico N n, (1 : ℝ) := by
    simp only [sum_sub_distrib, sum_add_distrib, mul_sum, mul_one]
  have hlow : ∑ k ∈ Ico N n, (- brk n (pσ σ p) C R D bm m k)
      ≤ ∑ k ∈ Ico N n, (aT n (pσ σ p) C R m k + D * eK n (pσ σ p) k - bm) :=
    sum_le_sum (fun k _ => coord_bracket n (pσ σ p) C R D bm m k)
  have hsub : ∑ k ∈ Ico N n, brk n (pσ σ p) C R D bm m k ≤ ∑ k ∈ range n, brk n (pσ σ p) C R D bm m k :=
    sum_le_sum_of_subset_of_nonneg (fun k hk => mem_range.2 (mem_Ico.1 hk).2)
      (fun k _ _ => brk_nonneg n (pσ σ p) C R D bm m k)
  rw [sum_neg_distrib, hsum, hch, hone] at hlow
  rw [hfu, hfS, hcard]
  linarith

/-- (A): Theorem 6.2 (d)-(e) at fixed Θ = t with the bracket average, G = all coordinates. -/
theorem avg_bracket {n : ℕ} (Fam : Finset (Fin n → Bool)) (hFam : Fam.Nonempty)
    (hcl : ∀ a ∈ Fam, ∀ b ∈ Fam, (fun i => a i && b i) ∈ Fam) {δ : ℝ} (hδ0 : -1 ≤ δ) (hδ1 : δ ≤ 1) (hτ : δ ^ 2 ≤ 1 / 2)
    {L : ℝ} (hL : 0 < L) (q m : ℝ) (hq : 0 ≤ q) (hm : 1 + q = 2 * m)
    (hFb : ∀ x y : ℝ, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
      0 ≤ binEntropy (x * y) + q * L * UCJ.phi (δ ^ 2) L x * UCJ.phi (δ ^ 2) L y - y * binEntropy x - x * binEntropy y)
    (hp : ∀ ω, 0 ≤ unif Fam ω) (hp1 : ∑ ω, unif Fam ω = 1) {κ C : ℝ} {R : ℝ → ℝ} (hI8 : UCThm62c.I8 κ C R)
    (D bm t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (bm * n - D * fH (unif Fam) univ) * t + D * delta n (fH (unif Fam)) t
        - κ * (delta n (fH (unif Fam)) t - t * delta' n (fH (unif Fam)) t)
      ≤ (1 / n.factorial : ℝ) * ∑ σ : Equiv.Perm (Fin n), ∑ k ∈ range n, brk n (pσ σ (unif Fam)) C R D bm m k := by
  have h := avg_order_13_1 Fam hFam hcl hδ0 hδ1 hτ hL q m hq hm hFb hp hp1 hI8 D bm t ht0 ht1
  have hlow : ∀ σ : Equiv.Perm (Fin n),
      -((1 / n.factorial : ℝ) * ∑ k ∈ range n, brk n (pσ σ (unif Fam)) C R D bm m k) ≤
      ∑ N ∈ range (n + 1), (1 / n.factorial : ℝ) * UCProfile.bin n (1 - t) N *
        (∑ k ∈ Ico N n, aT n (pσ σ (unif Fam)) C R m k
          + D * (fH (unif Fam) univ - fH (unif Fam) (UCPrefixLaw.S N σ))
          - bm * ((n : ℝ) - (UCPrefixLaw.S N σ).card)) := by
    intro σ
    have hb : ∑ N ∈ range (n + 1), (1 / n.factorial : ℝ) * UCProfile.bin n (1 - t) N *
        (- ∑ k ∈ range n, brk n (pσ σ (unif Fam)) C R D bm m k)
        = -((1 / n.factorial : ℝ) * ∑ k ∈ range n, brk n (pσ σ (unif Fam)) C R D bm m k) := by
      rw [← sum_mul, ← mul_sum, UCProfile.bin_sum, mul_one]; ring
    rw [← hb]
    apply sum_le_sum
    intro N hN
    have hNn : N ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hN)
    have hw : 0 ≤ (1 / n.factorial : ℝ) * UCProfile.bin n (1 - t) N :=
      mul_nonneg (by positivity) (UCProfile.bin_nonneg n (by linarith) (by linarith) N)
    exact mul_le_mul_of_nonneg_left (real_bracket σ hNn hp hp1 C R D bm m) hw
  have hs := sum_le_sum (fun σ (_ : σ ∈ (univ : Finset (Equiv.Perm (Fin n)))) => hlow σ)
  rw [sum_neg_distrib, ← mul_sum] at hs
  linarith

end UCBracket

#print axioms UCBracket.coord_bracket
#print axioms UCBracket.chain_Ico
#print axioms UCBracket.real_bracket
#print axioms UCBracket.avg_bracket
