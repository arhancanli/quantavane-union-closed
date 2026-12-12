import UCPrefixLaw
import UCDelta

/-! UCDelta2_red (RED CONTROL: 1/4 in place of 1/2 in delta_bound; must fail) (D2 step 36, 12 Dec 2026; hand-written): the δ(a0) bound of Theorem JB (e), glued to UCSubset.delta.
δ(t) = Σ_T w(T,t) f(T) - (1 - t) f(univ) (f(∅) = 0) equals (1/d!) Σ_σ Σ_{j<d} u^σ_j (P_j - (1 - t)) with
u^σ_j = f(S(j+1,σ)) - f(S(j,σ)) and P_j = P(N > j), N ~ Bin(d, 1 - t) (`delta_eq`: prefix law avg_prefix, telescoping,
tail_swap); with Σ_j P_j = d(1 - t) (`Pt_sum`, bin_mean) and UCDelta.delta_core_avg, for every real e* and t ∈ [0,1]:
  δ(t) ≤ (t - 1/2)(f(univ) - d e*) + (1/2)(1/d!) Σ_σ Σ_{j<d} |u^σ_j - e*|     (`delta_bound`). -/

open Real Finset

namespace UCDelta2_red
open UCSubset UCPrefixLaw

lemma S_zero {d : ℕ} (σ : Equiv.Perm (Fin d)) : S 0 σ = ∅ := by
  have h := S_card 0 σ; rw [Nat.min_zero] at h; exact Finset.card_eq_zero.1 h

lemma S_top {d : ℕ} (σ : Equiv.Perm (Fin d)) : S d σ = univ := by
  have h := S_card d σ; rw [min_self] at h
  exact Finset.eq_univ_of_card _ (by rw [h, Fintype.card_fin])

/-- tail probabilities P(N > j), N ~ Bin(d, 1 - t) -/
noncomputable def Pt (d : ℕ) (t : ℝ) (j : ℕ) : ℝ :=
  ∑ m ∈ range (d + 1), (if j < m then UCProfile.bin d (1 - t) m else 0)

lemma Pt_nonneg (d : ℕ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (j : ℕ) : 0 ≤ Pt d t j := by
  unfold Pt; apply sum_nonneg; intro m _
  split_ifs
  · exact UCProfile.bin_nonneg d (by linarith) (by linarith) m
  · exact le_rfl

lemma Pt_le_one (d : ℕ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (j : ℕ) : Pt d t j ≤ 1 := by
  unfold Pt
  calc ∑ m ∈ range (d + 1), (if j < m then UCProfile.bin d (1 - t) m else 0)
        ≤ ∑ m ∈ range (d + 1), UCProfile.bin d (1 - t) m := by
          apply sum_le_sum; intro m _
          split_ifs
          · exact le_rfl
          · exact UCProfile.bin_nonneg d (by linarith) (by linarith) m
    _ = 1 := UCProfile.bin_sum d (1 - t)

lemma Pt_sum (d : ℕ) (t : ℝ) : ∑ j ∈ range d, Pt d t j = d * (1 - t) := by
  have h := UCProfile.tail_swap d (UCProfile.bin d (1 - t)) (fun _ => (1 : ℝ))
  simp only [sum_const, card_range, nsmul_eq_mul, mul_one, one_mul] at h
  rw [← UCProfile.bin_mean d (1 - t)]
  unfold Pt; rw [← h]; apply sum_congr rfl; intro m _; ring

lemma tel {d : ℕ} (f : Finset (Fin d) → ℝ) (hf0 : f ∅ = 0) (σ : Equiv.Perm (Fin d)) (n : ℕ) :
    f (S n σ) = ∑ j ∈ range n, (f (S (j + 1) σ) - f (S j σ)) := by
  have h := Finset.sum_range_sub (fun j => f (S j σ)) n
  try simp only at h
  rw [h, S_zero, hf0, sub_zero]

theorem delta_eq (d : ℕ) (f : Finset (Fin d) → ℝ) (hf0 : f ∅ = 0) (t : ℝ) :
    delta d f t = ∑ σ : Equiv.Perm (Fin d), (1 / d.factorial : ℝ) *
      ∑ j ∈ range d, (f (S (j + 1) σ) - f (S j σ)) * (Pt d t j - (1 - t)) := by
  have hd : (d.factorial : ℝ) ≠ 0 := by positivity
  unfold delta
  rw [← avg_prefix d t f]
  have hσ : ∀ σ : Equiv.Perm (Fin d),
      ∑ n ∈ range (d + 1), (1 / d.factorial : ℝ) * UCProfile.bin d (1 - t) n * f (S n σ)
        = (1 / d.factorial : ℝ) * ∑ j ∈ range d, (f (S (j + 1) σ) - f (S j σ)) * Pt d t j := by
    intro σ
    have hs := UCProfile.tail_swap d (UCProfile.bin d (1 - t)) (fun j => f (S (j + 1) σ) - f (S j σ))
    calc ∑ n ∈ range (d + 1), (1 / d.factorial : ℝ) * UCProfile.bin d (1 - t) n * f (S n σ)
          = (1 / d.factorial : ℝ) * ∑ n ∈ range (d + 1), UCProfile.bin d (1 - t) n *
              ∑ j ∈ range n, (f (S (j + 1) σ) - f (S j σ)) := by
            rw [mul_sum]; apply sum_congr rfl; intro n _; rw [← tel f hf0 σ n]; ring
      _ = (1 / d.factorial : ℝ) * ∑ j ∈ range d, (f (S (j + 1) σ) - f (S j σ)) * Pt d t j := by
            rw [hs]; simp only [Pt]
  have hU : (1 - t) * f univ = ∑ σ : Equiv.Perm (Fin d), (1 / d.factorial : ℝ) *
      ∑ j ∈ range d, (f (S (j + 1) σ) - f (S j σ)) * (1 - t) := by
    have hs : ∀ σ : Equiv.Perm (Fin d), ∑ j ∈ range d, (f (S (j + 1) σ) - f (S j σ)) * (1 - t) = (1 - t) * f univ := by
      intro σ; rw [← sum_mul, ← tel f hf0 σ d, S_top]; ring
    rw [sum_congr rfl (fun σ _ => by rw [hs σ]), ← sum_mul, sum_const, card_univ, Fintype.card_perm, Fintype.card_fin,
      nsmul_eq_mul]
    field_simp
  rw [sum_congr rfl (fun σ _ => hσ σ), hU, ← sum_sub_distrib]
  apply sum_congr rfl; intro σ _
  rw [← mul_sub, ← sum_sub_distrib]
  congr 1; apply sum_congr rfl; intro j _; ring

theorem delta_bound (d : ℕ) (f : Finset (Fin d) → ℝ) (hf0 : f ∅ = 0) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (estar : ℝ) :
    delta d f t ≤ (t - 1 / 2) * (f univ - d * estar)
      + (1 / 4) * ∑ σ : Equiv.Perm (Fin d), (1 / d.factorial : ℝ) *
          ∑ j ∈ range d, |f (S (j + 1) σ) - f (S j σ) - estar| := by
  have hd : (d.factorial : ℝ) ≠ 0 := by positivity
  rw [delta_eq d f hf0 t]
  have h := UCDelta.delta_core_avg d t estar (fun _ : Equiv.Perm (Fin d) => (1 / d.factorial : ℝ))
    (fun _ => by positivity) (fun σ j => f (S (j + 1) σ) - f (S j σ)) (Pt d t)
    (Pt_nonneg d ht0 ht1) (Pt_le_one d ht0 ht1) (Pt_sum d t)
  beta_reduce at h
  have hK : ∑ σ : Equiv.Perm (Fin d), (1 / d.factorial : ℝ) * ∑ j ∈ range d, (f (S (j + 1) σ) - f (S j σ) - estar)
      = f univ - d * estar := by
    have hs : ∀ σ : Equiv.Perm (Fin d), ∑ j ∈ range d, (f (S (j + 1) σ) - f (S j σ) - estar) = f univ - d * estar := by
      intro σ; rw [sum_sub_distrib, ← tel f hf0 σ d, S_top, sum_const, card_range, nsmul_eq_mul]
    rw [sum_congr rfl (fun σ _ => by rw [hs σ]), ← sum_mul, sum_const, card_univ, Fintype.card_perm, Fintype.card_fin,
      nsmul_eq_mul]
    field_simp
  rw [hK] at h; exact h

end UCDelta2_red

#print axioms UCDelta2_red.delta_eq
#print axioms UCDelta2_red.delta_bound
