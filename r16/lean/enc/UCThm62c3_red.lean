import UCThm62c
import UCRedL61

/-! RED CONTROL for UCThm62c3 (D2 step 28): the proof script of `t_coord` verbatim with the planted false factor 2 on
(E sqrt(Q h(Q)))^2. Must FAIL (rc=1). -/

open Real Finset

namespace UCThm62c3
open UCEntropy UCProto UCCouple UCGap UCFibre UCThm62c

theorem t_coord_red {n N k : ℕ} (hNk : N ≤ k) (hkn : k ≤ n) (p : (Fin n → Bool) → ℝ) (hp : ∀ ω, 0 ≤ p ω)
    (hp1 : ∑ ω, p ω = 1) (m : ℝ) :
    2 * (∑ b : Fin k → Bool, law p (pre n k) b * Real.sqrt (Q n p k b * binEntropy (Q n p k b))) ^ 2
      - m * condEnt p (co n k) (pre n k)
      ≤ ∑ b : Fin k → Bool, law p (pre n k) b * (pN n p N k (pre k N b) - m) * binEntropy (Q n p k b) := by
  obtain ⟨s, hsdef⟩ : ∃ s : Finset (Fin k → Bool), s = univ.filter (fun b => 0 < law p (pre n k) b) := ⟨_, rfl⟩
  have hmem : ∀ b ∈ s, 0 < law p (pre n k) b := by
    intro b hb; rw [hsdef] at hb; exact (mem_filter.mp hb).2
  have hsu : ∀ g : (Fin k → Bool) → ℝ, (∀ b, law p (pre n k) b = 0 → g b = 0) → ∑ b ∈ s, g b = ∑ b, g b := by
    intro g hg
    rw [hsdef]
    apply sum_filter_of_ne
    intro b _ hne
    rcases (law_nonneg hp (pre n k) b).lt_or_eq with h | h
    · exact h
    · exact absurd (hg b h.symm) hne
  have hfib : ∀ g : (Fin k → Bool) → ℝ, (∀ b, law p (pre n k) b = 0 → g b = 0) → ∀ a : Fin N → Bool,
      ∑ b ∈ s.filter (fun b => pre k N b = a), g b = fsum (pre k N) a g := by
    intro g hg a
    rw [sum_filter]; unfold fsum
    exact hsu _ (fun b hb => by simp only [hg b hb, ite_self])
  have hQ := fun b => Q_mem n p hp k b
  have hH : ∀ b, 0 ≤ binEntropy (Q n p k b) := fun b => binEntropy_nonneg (hQ b).1 (hQ b).2
  have hw1 : ∑ b ∈ s, law p (pre n k) b = 1 := by
    rw [hsu _ (fun b hb => hb), law_sum, hp1]
  have L := UCReduction.lemma61 s (pre k N) (law p (pre n k)) (Q n p k) (fun b => binEntropy (Q n p k b))
    hmem hw1 (fun b _ => (hQ b).1) (fun b _ => hH b)
  have hblk : ∀ a ∈ s.image (pre k N),
      (∑ b ∈ s.filter (fun b => pre k N b = a), law p (pre n k) b * Q n p k b) *
        (∑ b ∈ s.filter (fun b => pre k N b = a), law p (pre n k) b * binEntropy (Q n p k b)) /
        (∑ b ∈ s.filter (fun b => pre k N b = a), law p (pre n k) b)
      = ∑ b ∈ s.filter (fun b => pre k N b = a), law p (pre n k) b * pN n p N k (pre k N b) * binEntropy (Q n p k b) := by
    intro a _
    have hx := xbar_eq hNk hkn p hp a
    rw [hfib (fun b => law p (pre n k) b * Q n p k b) (fun b hb => by simp [hb]) a,
      hfib (fun b => law p (pre n k) b) (fun b hb => hb) a, mul_div_right_comm, hx, mul_sum]
    apply sum_congr rfl; intro b hb
    rw [(mem_filter.mp hb).2]; ring
  have R : ∑ a ∈ s.image (pre k N), (∑ b ∈ s.filter (fun b => pre k N b = a), law p (pre n k) b * Q n p k b) *
        (∑ b ∈ s.filter (fun b => pre k N b = a), law p (pre n k) b * binEntropy (Q n p k b)) /
        (∑ b ∈ s.filter (fun b => pre k N b = a), law p (pre n k) b)
      = ∑ b, law p (pre n k) b * pN n p N k (pre k N b) * binEntropy (Q n p k b) := by
    rw [sum_congr rfl hblk, sum_fiberwise_of_maps_to (fun b hb => mem_image_of_mem (pre k N) hb)]
    exact hsu _ (fun b hb => by simp [hb])
  have Lft : ∑ b ∈ s, law p (pre n k) b * Real.sqrt (Q n p k b * binEntropy (Q n p k b))
      = ∑ b, law p (pre n k) b * Real.sqrt (Q n p k b * binEntropy (Q n p k b)) := hsu _ (fun b hb => by simp [hb])
  rw [Lft, R] at L
  have e1 : ∑ b, law p (pre n k) b * (pN n p N k (pre k N b) - m) * binEntropy (Q n p k b)
      = ∑ b, law p (pre n k) b * pN n p N k (pre k N b) * binEntropy (Q n p k b) - m * condEnt p (co n k) (pre n k) := by
    rw [e_eq, mul_sum, ← sum_sub_distrib]; apply sum_congr rfl; intro b _; ring
  rw [e1]; linarith

end UCThm62c3
