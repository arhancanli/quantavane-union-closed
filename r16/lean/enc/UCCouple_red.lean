import UCCouple
open Real Finset UCEntropy UCProto UCCouple
-- RED: the second budget inequality with the bound lowered by 1 must FAIL
example (n : ℕ) (p : (Fin n → Bool) → ℝ) (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1)
    (S : Finset (Fin n → Bool)) (hS : ∀ ω, p ω ≠ 0 → ω ∈ S)
    (hcl : ∀ a ∈ S, ∀ b ∈ S, (fun i => a i && b i) ∈ S) {δ : ℝ} (hδ0 : -1 ≤ δ) (hδ1 : δ ≤ 1) :
    ∑ k ∈ range n, V n p δ k ≤ log S.card - 1 :=
  sumV_le_log_card n p hp hp1 S hS hcl hδ0 hδ1
