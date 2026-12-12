import UCTside

/-! UCI8 (D2 step 36, 12 Dec 2026; hand-written): the input (I8) for finite laws, reduced in Lean to its pointwise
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
    (hpw : ∀ a : ℝ, 0 < a → a < 1 → PW κ C R a) : UCThm62c.I8 κ C R := by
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

/-- C2 form (slope κ h(a)/a - δ0): Gcov(a, ·) ≥ 0 on [0,1] gives PW(a) -/
lemma pw_of_Gcov {κ C : ℝ} {R : ℝ → ℝ} (a δ0 : ℝ) (ha : 0 < a)
    (hG : ∀ x : ℝ, 0 ≤ x → x ≤ 1 →
      0 ≤ κ * binEntropy a * x / a + δ0 * (a - x) - (x + κ - a) * binEntropy x + C * R x) : PW κ C R a := by
  refine ⟨κ * binEntropy a / a - δ0, fun x hx0 hx1 => ?_⟩
  have e : κ * binEntropy a + (κ * binEntropy a / a - δ0) * (x - a)
      = κ * binEntropy a * x / a + δ0 * (a - x) := by
    field_simp; ring
  have := hG x hx0 hx1
  rw [e]; nlinarith

/-- C3/C4 form (slope κ h'(a) + h(a)): (x - a)(h x - h a) ≤ κ KL(x‖a) and C R ≥ 0 give PW(a);
here KL(x‖a) = h(a) + log((1-a)/a)(x - a) - h(x) -/
lemma pw_of_KL {κ C : ℝ} {R : ℝ → ℝ} (a : ℝ) (hCR : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → 0 ≤ C * R x)
    (hK : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → (x - a) * (binEntropy x - binEntropy a)
      ≤ κ * (binEntropy a + Real.log ((1 - a) / a) * (x - a) - binEntropy x)) : PW κ C R a := by
  refine ⟨κ * Real.log ((1 - a) / a) + binEntropy a, fun x hx0 hx1 => ?_⟩
  have h1 := hK x hx0 hx1
  have h2 := hCR x hx0 hx1
  nlinarith

/-- R(x) = F(r, x)/(qL), the remainder in (I8) -/
noncomputable def Rr (q L δ r : ℝ) (x : ℝ) : ℝ :=
  (binEntropy (r * x) + q * L * UCJ.phi (δ ^ 2) L x - x * binEntropy r - r * binEntropy x) / (q * L)

/-- R ≥ 0 on [0,1] from N8 (d) (F ≥ 0) at the point (r, x), φ(r) = 1 -/
lemma Rr_nonneg {q L δ r : ℝ} (hqL : 0 < q * L) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hφr : UCJ.phi (δ ^ 2) L r = 1)
    (hFb : ∀ x y : ℝ, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
      0 ≤ binEntropy (x * y) + q * L * UCJ.phi (δ ^ 2) L x * UCJ.phi (δ ^ 2) L y - y * binEntropy x - x * binEntropy y) :
    ∀ x : ℝ, 0 ≤ x → x ≤ 1 → 0 ≤ Rr q L δ r x := by
  intro x hx0 hx1
  have h := hFb r x hr0 hr1 hx0 hx1
  rw [hφr, mul_one] at h
  exact div_nonneg h hqL.le

end UCI8

namespace UCTside
open UCEntropy UCProto UCFibre UCThm62d UCThm62d2 UCSubset UCOrder UCBracket

/-- Theorem 6.2 (d)-(e), T side, Θ-integrated, with (I8) replaced by its pointwise form PW (for a ∈ (0,1)) and
R = F(r, ·)/(qL); the remaining hypotheses are N8 (d) (hFb), PW, and the scalar facts κ > 0, C ≥ 0, q > 0, r ∈ [0,1], φ(r) = 1. -/
theorem thm62d_T_pw {n g : ℕ} (hg : g ≤ n)
    (Fam : Finset (Fin n → Bool)) (hFam : Fam.Nonempty)
    (hcl : ∀ a ∈ Fam, ∀ b ∈ Fam, (fun i => a i && b i) ∈ Fam) {δ : ℝ} (hδ0 : -1 ≤ δ) (hδ1 : δ ≤ 1) (hτ : δ ^ 2 ≤ 1 / 2)
    {L : ℝ} (hL : 0 < L) (q m : ℝ) (hq : 0 < q) (hm : 1 + q = 2 * m)
    (hFb : ∀ x y : ℝ, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
      0 ≤ binEntropy (x * y) + q * L * UCJ.phi (δ ^ 2) L x * UCJ.phi (δ ^ 2) L y - y * binEntropy x - x * binEntropy y)
    (hp : ∀ ω, 0 ≤ unif Fam ω) (hp1 : ∑ ω, unif Fam ω = 1) {κ C r : ℝ} (hC : 0 ≤ C)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hφr : UCJ.phi (δ ^ 2) L r = 1)
    (hpw : ∀ a : ℝ, 0 < a → a < 1 → UCI8.PW κ C (UCI8.Rr q L δ r) a)
    (D bm a0 β b0 K : ℝ) (hκ : 0 < κ) (ha0 : 0 < a0) (ha1 : a0 < 1) (hβ : β = 1 - D / κ) (hβ0 : 0 < β)
    (hb0 : b0 = a0 ^ β) (hb1 : b0 ≠ 1) (hK : K = β * b0 / (1 - b0)) :
    (bm * g - D * fG hg (unif Fam) univ) * (∫ t in a0..1, t * (K * t ^ (-β - 1)))
        - (κ - D) / (1 - b0) * delta g (fG hg (unif Fam)) a0
        + (1 / g.factorial : ℝ) * ∑ τ : Equiv.Perm (Fin g), ∑ k ∈ Ico g n, tT n (pσ (extG hg τ) (unif Fam)) m k
      ≤ (1 / g.factorial : ℝ) * ∑ τ : Equiv.Perm (Fin g), ∑ k ∈ range g,
          brk n (pσ (extG hg τ) (unif Fam)) C (UCI8.Rr q L δ r) D bm m k := by
  have hqL : 0 < q * L := mul_pos hq hL
  have hR := UCI8.Rr_nonneg hqL hr0 hr1 hφr hFb
  have hI8 := UCI8.I8_of_pw hκ.le hC hR hpw
  exact thm62d_T hg Fam hFam hcl hδ0 hδ1 hτ hL q m hq.le hm hFb hp hp1 hI8 D bm a0 β b0 K hκ ha0 ha1 hβ hβ0 hb0 hb1 hK

end UCTside

#print axioms UCI8.I8_of_pw
#print axioms UCI8.pw_of_Gcov
#print axioms UCI8.pw_of_KL
#print axioms UCI8.Rr_nonneg
#print axioms UCTside.thm62d_T_pw
