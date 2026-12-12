import UCFibre

/-! UCThm62c (D2 step 26, 12 Dec 2026; hand-written): Theorem 6.2 (c), the coordinates of G \ S, per coordinate.
With S = the first N coordinates placed first and N ≤ k: p_k = E[Q_k | A_S] (`xbar_eq`: the fibre mean of Q_k is
p_k(a) = P(A_k = 1 | A_<N = a)), so E[(p_k - m) h(Q_k)] = E[(Q_k - m) h(Q_k)] - E Cov(Q_k, h(Q_k) | A_S), and (I8) for the
conditional laws (`I8`, a hypothesis) gives (`thm62c_coord`)
  E[(p_k - m) h(Q_k)] ≥ E[(Q_k - m) h(Q_k)] - κ (E h(p_k) - e_k) - C R̄_k,
which is the manuscript's bound with E[(Q_k - m) h(Q_k)] = -D e_k + b_m m + σ'_k (the definition of σ'). -/

open Real Finset

namespace UCThm62c
open UCEntropy UCProto UCCouple UCGap UCFibre

/-- the input (I8) for finite laws (a hypothesis here; certified by two programs, manuscript Appendix A) -/
def I8 (κ C : ℝ) (R : ℝ → ℝ) : Prop :=
  ∀ (ι : Type) [Fintype ι] (ν : ι → ℝ) (Y : ι → ℝ), (∀ i, 0 ≤ ν i) → ∑ i, ν i = 1 → (∀ i, 0 ≤ Y i ∧ Y i ≤ 1) →
    ∑ i, ν i * (Y i * binEntropy (Y i)) - (∑ i, ν i * Y i) * ∑ i, ν i * binEntropy (Y i)
      ≤ κ * (binEntropy (∑ i, ν i * Y i) - ∑ i, ν i * binEntropy (Y i)) + C * ∑ i, ν i * R (Y i)

section agg
variable {β α : Type} [Fintype β] [Fintype α] [DecidableEq α]

noncomputable def fsum (pr : β → α) (a : α) (g : β → ℝ) : ℝ := ∑ b, if pr b = a then g b else 0

lemma fsum_total (pr : β → α) (g : β → ℝ) : ∑ a, fsum pr a g = ∑ b, g b := by
  simp only [fsum]; rw [sum_comm]; apply sum_congr rfl; intro b _; simp

lemma fsum_congr_fib (pr : β → α) (a : α) (G : α → β → ℝ) :
    fsum pr a (fun b => G (pr b) b) = fsum pr a (fun b => G a b) := by
  simp only [fsum]; apply sum_congr rfl; intro b _; split_ifs with hb
  · rw [hb]
  · rfl

lemma fsum_lin (pr : β → α) (a : α) (u v : β → ℝ) (c : ℝ) :
    fsum pr a (fun b => u b - c * v b) = fsum pr a u - c * fsum pr a v := by
  simp only [fsum]; rw [mul_sum, ← sum_sub_distrib]; apply sum_congr rfl; intro b _; split_ifs <;> simp

lemma fsum_nu (pr : β → α) (a : α) (P g : β → ℝ) (Pa : ℝ) :
    ∑ b, (if pr b = a then P b / Pa else 0) * g b = fsum pr a (fun b => P b * g b) / Pa := by
  unfold fsum; rw [sum_div]; apply sum_congr rfl; intro b _; split_ifs <;> ring

/-- one fibre: (I8) for the conditional law, multiplied by the fibre weight -/
lemma fibre_cov (pr : β → α) (P X : β → ℝ) (hP : ∀ b, 0 ≤ P b) (hX : ∀ b, 0 ≤ X b ∧ X b ≤ 1) {κ C : ℝ}
    {R : ℝ → ℝ} (hI8 : I8 κ C R) (a : α) :
    fsum pr a (fun b => P b * (X b * binEntropy (X b)))
      - fsum pr a (fun b => P b * X b) / fsum pr a P * fsum pr a (fun b => P b * binEntropy (X b))
      ≤ κ * (fsum pr a P * binEntropy (fsum pr a (fun b => P b * X b) / fsum pr a P)
          - fsum pr a (fun b => P b * binEntropy (X b))) + C * fsum pr a (fun b => P b * R (X b)) := by
  set Pa := fsum pr a P with hPadef
  have hPa0 : 0 ≤ Pa := sum_nonneg (fun b _ => by split_ifs; exact hP b; exact le_refl 0)
  rcases hPa0.lt_or_eq with hpos | hzero
  · have hν0 : ∀ b, 0 ≤ (if pr b = a then P b / Pa else 0) := by
      intro b; split_ifs; exact div_nonneg (hP b) hpos.le; exact le_refl 0
    have hν1 : ∑ b, (if pr b = a then P b / Pa else 0) = 1 := by
      have := fsum_nu pr a P (fun _ => 1) Pa
      simp only [mul_one] at this
      rw [this, ← hPadef, div_self hpos.ne']
    have h := hI8 β (fun b => if pr b = a then P b / Pa else 0) X hν0 hν1 hX
    simp only [fsum_nu] at h
    have hu : Pa * Pa⁻¹ = 1 := mul_inv_cancel₀ hpos.ne'
    have h' := mul_le_mul_of_nonneg_left h hpos.le
    linear_combination h' - (fsum pr a (fun b => P b * (X b * binEntropy (X b)))
      - fsum pr a (fun b => P b * X b) * Pa⁻¹ * fsum pr a (fun b => P b * binEntropy (X b))
      + κ * fsum pr a (fun b => P b * binEntropy (X b)) - C * fsum pr a (fun b => P b * R (X b))) * hu
  · have hz : ∀ b, pr b = a → P b = 0 := by
      intro b hb
      have hs : ∑ b, (if pr b = a then P b else 0) = 0 := hzero.symm
      rw [sum_eq_zero_iff_of_nonneg (fun b _ => by split_ifs; exact hP b; exact le_refl 0)] at hs
      have := hs b (mem_univ b); rw [if_pos hb] at this; exact this
    have f0 : ∀ g : β → ℝ, fsum pr a (fun b => P b * g b) = 0 := by
      intro g; unfold fsum; apply sum_eq_zero; intro b _; split_ifs with hb
      · simp only [hz b hb, zero_mul]
      · rfl
    rw [f0, f0, f0, f0, ← hzero]; simp

/-- the fibres aggregated: E[(X - E[X | pr]) h(X)] ≤ κ (E h(E[X | pr]) - E h(X)) + C E R(X) -/
theorem cov_agg (pr : β → α) (P X : β → ℝ) (hP : ∀ b, 0 ≤ P b) (hX : ∀ b, 0 ≤ X b ∧ X b ≤ 1) {κ C : ℝ}
    {R : ℝ → ℝ} (hI8 : I8 κ C R) :
    ∑ b, P b * (X b - fsum pr (pr b) (fun b => P b * X b) / fsum pr (pr b) P) * binEntropy (X b)
      ≤ κ * (∑ a, fsum pr a P * binEntropy (fsum pr a (fun b => P b * X b) / fsum pr a P)
          - ∑ b, P b * binEntropy (X b)) + C * ∑ b, P b * R (X b) := by
  have e1 : ∑ b, P b * (X b - fsum pr (pr b) (fun b => P b * X b) / fsum pr (pr b) P) * binEntropy (X b)
      = ∑ a, (fsum pr a (fun b => P b * (X b * binEntropy (X b)))
        - fsum pr a (fun b => P b * X b) / fsum pr a P * fsum pr a (fun b => P b * binEntropy (X b))) := by
    rw [← fsum_total pr]; apply sum_congr rfl; intro a _
    rw [fsum_congr_fib pr a (fun a' b => P b * (X b - fsum pr a' (fun b => P b * X b) / fsum pr a' P) * binEntropy (X b))]
    beta_reduce
    rw [show (fun b => P b * (X b - fsum pr a (fun b => P b * X b) / fsum pr a P) * binEntropy (X b))
      = (fun b => P b * (X b * binEntropy (X b)) - fsum pr a (fun b => P b * X b) / fsum pr a P * (P b * binEntropy (X b)))
      by funext b; ring, fsum_lin]
  rw [e1]
  refine le_trans (sum_le_sum (fun a _ => fibre_cov pr P X hP hX hI8 a)) (le_of_eq ?_)
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_sub_distrib, fsum_total pr (fun b => P b * binEntropy (X b)),
    fsum_total pr (fun b => P b * R (X b))]

end agg

lemma fib_sum {n N k : ℕ} (hNk : N ≤ k) (hkn : k ≤ n) (g : (Fin n → Bool) → ℝ) (a : Fin N → Bool) :
    fsum (pre k N) a (fun b => law g (pre n k) b) = law g (pre n N) a := by
  unfold fsum law
  rw [← sum_filter]
  have hm : ∀ ω ∈ univ.filter (fun ω => pre n N ω = a), pre n k ω ∈ univ.filter (fun b => pre k N b = a) := by
    intro ω hω; simp only [mem_filter, mem_univ, true_and] at hω ⊢; rw [← pre_pre hNk hkn]; exact hω
  rw [← sum_fiberwise_of_maps_to hm]
  apply sum_congr rfl; intro b hb
  simp only [mem_filter, mem_univ, true_and] at hb
  apply sum_congr _ (fun _ _ => rfl)
  ext ω; simp only [mem_filter, mem_univ, true_and]
  constructor
  · intro h; exact ⟨by rw [pre_pre hNk hkn, h]; exact hb, h⟩
  · intro h; exact h.2

lemma xbar_eq {n N k : ℕ} (hNk : N ≤ k) (hkn : k ≤ n) (p : (Fin n → Bool) → ℝ) (hp : ∀ ω, 0 ≤ p ω)
    (a : Fin N → Bool) :
    fsum (pre k N) a (fun b => law p (pre n k) b * Q n p k b) / fsum (pre k N) a (law p (pre n k))
      = pN n p N k a := by
  have h1 : ∀ b, law p (pre n k) b * Q n p k b = law (UCEntropy.restrict p (co n k) true) (pre n k) b := by
    intro b; unfold Q
    rcases eq_or_ne (law p (pre n k) b) 0 with h | h
    · have h0 := law_nonneg (restrict_nonneg hp (co n k) true) (pre n k) b
      have h2 := law_restrict_le hp (co n k) (pre n k) b true
      rw [h] at h2 ⊢; rw [zero_mul]; linarith
    · field_simp
  simp only [h1]
  rw [fib_sum hNk hkn, show (law p (pre n k)) = fun b => law p (pre n k) b from rfl, fib_sum hNk hkn]; rfl

/-- THEOREM 6.2 (c), one coordinate k of G \ S (S = the first N coordinates, N ≤ k < n), for every law p:
E[(p_k - m) h(Q_k)] ≥ E[(Q_k - m) h(Q_k)] - κ (E h(p_k) - e_k) - C E R(Q_k), given (I8). -/
theorem thm62c_coord {n N k : ℕ} (hNk : N ≤ k) (hkn : k ≤ n) (p : (Fin n → Bool) → ℝ) (hp : ∀ ω, 0 ≤ p ω)
    {κ C : ℝ} {R : ℝ → ℝ} (hI8 : I8 κ (-1) R) (m : ℝ) :
    ∑ b : Fin k → Bool, law p (pre n k) b * (Q n p k b - m) * binEntropy (Q n p k b)
      - κ * (∑ a : Fin N → Bool, law p (pre n N) a * binEntropy (pN n p N k a) - condEnt p (co n k) (pre n k))
      - C * ∑ b : Fin k → Bool, law p (pre n k) b * R (Q n p k b)
      ≤ ∑ b : Fin k → Bool, law p (pre n k) b * (pN n p N k (pre k N b) - m) * binEntropy (Q n p k b) := by
  have h := cov_agg (pre k N) (fun b => law p (pre n k) b) (Q n p k) (fun b => law_nonneg hp _ _)
    (fun b => Q_mem n p hp k b) hI8
  have hx : ∀ a, fsum (pre k N) a (fun b => law p (pre n k) b * Q n p k b) / fsum (pre k N) a (fun b => law p (pre n k) b)
      = pN n p N k a := xbar_eq hNk hkn p hp
  have hPa : ∀ a, fsum (pre k N) a (fun b => law p (pre n k) b) = law p (pre n N) a := fib_sum hNk hkn p
  have hx' : ∀ a, fsum (pre k N) a (fun b => law p (pre n k) b * Q n p k b) / law p (pre n N) a = pN n p N k a :=
    fun a => by rw [← hPa a]; exact hx a
  simp only [hPa] at h
  simp only [hx'] at h
  rw [e_eq]
  have e2 : ∑ b : Fin k → Bool, law p (pre n k) b * (pN n p N k (pre k N b) - m) * binEntropy (Q n p k b)
      = ∑ b : Fin k → Bool, law p (pre n k) b * (Q n p k b - m) * binEntropy (Q n p k b)
        - ∑ b : Fin k → Bool, law p (pre n k) b * (Q n p k b - pN n p N k (pre k N b)) * binEntropy (Q n p k b) := by
    rw [← sum_sub_distrib]; apply sum_congr rfl; intro b _; ring
  rw [e2]; linarith

end UCThm62c

#print axioms UCThm62c.fibre_cov
#print axioms UCThm62c.cov_agg
#print axioms UCThm62c.xbar_eq
#print axioms UCThm62c.thm62c_coord
