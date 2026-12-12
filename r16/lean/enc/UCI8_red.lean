import UCTside

/-! UCI8_red (RED CONTROL: conclusion with κ/2 in place of κ; must fail) (D2 step 36, 12 Dec 2026; hand-written): the input (I8) for finite laws, reduced in Lean to its pointwise
supporting-line form (manuscript r13/SELF_CONTAINED_v4_e290.md, Appendix A.7, first line):
  PW(a): ∃ λ, ∀ x ∈ [0,1], (x - a + κ) h(x) - C R(x) ≤ κ h(a) + λ (x - a),   for every a ∈ (0,1)
(`I8_of_pw`; the means a = 0 and a = 1 are degenerate laws and need only κ, C ≥ 0 and R ≥ 0).
R(x) = F(r,x)/(qL) (`Rr`) is ≥ 0 by N8 (d) itself at y = r with φ(r) = 1 (`Rr_nonneg`).
The two certificate forms used by the checks C1-C4 are reduced to PW as well: C2 (`pw_of_Gcov`, slope κ h(a)/a - δ0)
and C3/C4 (`pw_of_KL`, slope κ h'(a) + h(a), h'(a) = log((1-a)/a)).
`thm62d_T_pw`: Theorem 6.2 (d)-(e) (UCTside.thm62d_T) with (I8) replaced by PW, so 6.2 (d) assumes N8 (d) (hFb) and the
two-variable pointwise inequality PW(a) for a ∈ (0,1) (a finite interval certificate, checks C1-C4, still to be put in Lean). -/

open Real Finset intervalIntegral MeasureTheory

namespace UCI8

/-- the pointwise supporting-line form of (I8) at the mean a -/
def PW (κ C : ℝ) (R : ℝ → ℝ) (a : ℝ) : Prop :=
  ∃ lam : ℝ, ∀ x : ℝ, 0 ≤ x → x ≤ 1 →
    (x - a + κ) * binEntropy x - C * R x ≤ κ * binEntropy a + lam * (x - a)

lemma mean_mem {ι : Type} [Fintype ι] (ν Y : ι → ℝ) (hν : ∀ i, 0 ≤ ν i) (h1 : ∑ i, ν i = 1)
    (hY : ∀ i, 0 ≤ Y i ∧ Y i ≤ 1) : 0 ≤ ∑ i, ν i * Y i ∧ ∑ i, ν i * Y i ≤ 1 := by
  constructor
  · exact sum_nonneg (fun i _ => mul_nonneg (hν i) (hY i).1)
  · calc ∑ i, ν i * Y i ≤ ∑ i, ν i * 1 := sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hY i).2 (hν i))
      _ = 1 := by simp [h1]

/-- a degenerate law (every atom of positive weight has h(Y) = 0) satisfies (I8) when κ, C ≥ 0 and R ≥ 0 -/
lemma I8_degenerate {ι : Type} [Fintype ι] (ν Y : ι → ℝ) {κ C : ℝ} {R : ℝ → ℝ} (hκ : 0 ≤ κ) (hC : 0 ≤ C)
    (hR : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → 0 ≤ R x) (hν : ∀ i, 0 ≤ ν i) (h1 : ∑ i, ν i = 1)
    (hY : ∀ i, 0 ≤ Y i ∧ Y i ≤ 1) (hz : ∀ i, ν i * binEntropy (Y i) = 0) :
    ∑ i, ν i * (Y i * binEntropy (Y i)) - (∑ i, ν i * Y i) * ∑ i, ν i * binEntropy (Y i)
      ≤ κ * (binEntropy (∑ i, ν i * Y i) - ∑ i, ν i * binEntropy (Y i)) + C * ∑ i, ν i * R (Y i) := by
  have e1 : ∑ i, ν i * (Y i * binEntropy (Y i)) = 0 := by
    apply sum_eq_zero; intro i _
    have := hz i
    calc ν i * (Y i * binEntropy (Y i)) = Y i * (ν i * binEntropy (Y i)) := by ring
      _ = 0 := by rw [this, mul_zero]
  have e2 : ∑ i, ν i * binEntropy (Y i) = 0 := sum_eq_zero (fun i _ => hz i)
  have hm := mean_mem ν Y hν h1 hY
  have hb : 0 ≤ binEntropy (∑ i, ν i * Y i) := binEntropy_nonneg hm.1 hm.2
  have hRs : 0 ≤ ∑ i, ν i * R (Y i) := sum_nonneg (fun i _ => mul_nonneg (hν i) (hR _ (hY i).1 (hY i).2))
  rw [e1, e2]
  have := mul_nonneg hκ hb
  have := mul_nonneg hC hRs
  nlinarith

/-- (I8) from its pointwise form: take expectations of PW at a = E Y -/
theorem I8_of_pw {κ C : ℝ} {R : ℝ → ℝ} (hκ : 0 ≤ κ) (hC : 0 ≤ C) (hR : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → 0 ≤ R x)
    (hpw : ∀ a : ℝ, 0 < a → a < 1 → PW κ C R a) : UCThm62c.I8 (κ / 2) C R := by
  intro ι _ ν Y hν h1 hY
  have hm := mean_mem ν Y hν h1 hY
  rcases eq_or_lt_of_le hm.1 with h0 | hpos
  · -- mean 0: every atom of positive weight is at 0
    apply I8_degenerate ν Y hκ hC hR hν h1 hY
    intro i
    have hz : ∀ j ∈ (univ : Finset ι), ν j * Y j = 0 :=
      (sum_eq_zero_iff_of_nonneg (fun j _ => mul_nonneg (hν j) (hY j).1)).1 h0.symm
    rcases mul_eq_zero.1 (hz i (mem_univ i)) with h | h
    · rw [h, zero_mul]
    · rw [h, binEntropy_zero, mul_zero]
  rcases eq_or_lt_of_le hm.2 with h1' | hlt
  · -- mean 1: every atom of positive weight is at 1
    apply I8_degenerate ν Y hκ hC hR hν h1 hY
    intro i
    have hs : ∑ j, ν j * (1 - Y j) = 0 := by
      have : ∑ j, ν j * (1 - Y j) = ∑ j, ν j - ∑ j, ν j * Y j := by
        rw [← sum_sub_distrib]; apply sum_congr rfl; intro j _; ring
      rw [this, h1, h1']; ring
    have hz : ∀ j ∈ (univ : Finset ι), ν j * (1 - Y j) = 0 :=
      (sum_eq_zero_iff_of_nonneg (fun j _ => mul_nonneg (hν j) (by linarith [(hY j).2]))).1 hs
    rcases mul_eq_zero.1 (hz i (mem_univ i)) with h | h
    · rw [h, zero_mul]
    · have : Y i = 1 := by linarith
      rw [this, binEntropy_one, mul_zero]
  -- interior mean
  obtain ⟨lam, hl⟩ := hpw _ hpos hlt
  generalize ha : ∑ i, ν i * Y i = a at hl ⊢
  have hsum : ∑ i, ν i * ((Y i - a + κ) * binEntropy (Y i) - C * R (Y i))
      ≤ ∑ i, ν i * (κ * binEntropy a + lam * (Y i - a)) :=
    sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hl (Y i) (hY i).1 (hY i).2) (hν i))
  have eL : ∑ i, ν i * ((Y i - a + κ) * binEntropy (Y i) - C * R (Y i))
      = ∑ i, ν i * (Y i * binEntropy (Y i)) - a * ∑ i, ν i * binEntropy (Y i)
        + κ * ∑ i, ν i * binEntropy (Y i) - C * ∑ i, ν i * R (Y i) := by
    rw [mul_sum, mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib, ← sum_sub_distrib]
    apply sum_congr rfl; intro i _; ring
  have eR : ∑ i, ν i * (κ * binEntropy a + lam * (Y i - a))
      = (κ * binEntropy a - lam * a) * ∑ i, ν i + lam * ∑ i, ν i * Y i := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl; intro i _; ring
  rw [eL, eR, h1, ha] at hsum
  nlinarith

end UCI8

#print axioms UCI8.I8_of_pw
