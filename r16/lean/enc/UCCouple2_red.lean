import UCCouple2
open Real Finset UCEntropy UCProto UCCouple
-- RED: the fibre inequality with 0 replaced by -1 must FAIL
example (n N : ℕ) (hN : N ≤ n) (S : Finset (Fin n → Bool))
    (hcl : ∀ a ∈ S, ∀ b ∈ S, (fun i => a i && b i) ∈ S) (a : Fin N → Bool)
    (ha : (S.filter (fun ω => pre n N ω = a)).Nonempty) {δ : ℝ} (hδ0 : -1 ≤ δ) (hδ1 : δ ≤ 1)
    (q m : ℝ) (hq : 0 ≤ q) (hm : 1 + q = 2 * m) (s : ℕ → ℝ) :
    let Sa := S.filter (fun ω => pre n N ω = a)
    let pa : (Fin n → Bool) → ℝ := fun ω => if ω ∈ Sa then 1 / (Sa.card : ℝ) else 0
    (∀ k ∈ range n, 0 ≤ U n pa k + q * V n pa δ k - 2 * s k * condEnt pa (co n k) (pre n k)) →
    ∑ k ∈ Ico N n, (s k - m) * condEnt pa (co n k) (pre n k) ≤ -1 :=
  fibre_ineq n N hN S hcl a ha hδ0 hδ1 q m hq hm s
