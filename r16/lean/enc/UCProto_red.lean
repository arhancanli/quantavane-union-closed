import UCProto
open Real Finset UCEntropy UCProto
-- RED: the bound of Lemma 5.1 (i) lowered by 1 must not follow from the green theorem
example (n : ℕ) (p : (Fin n → Bool) → ℝ) (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1)
    (S : Finset (Fin n → Bool)) (hS : ∀ ω, p ω ≠ 0 → ω ∈ S)
    (hcl : ∀ a ∈ S, ∀ b ∈ S, (fun i => a i && b i) ∈ S) :
    ∑ k ∈ range n, U n p k ≤ log S.card - 1 := sumU_le_log_card n p hp hp1 S hS hcl
