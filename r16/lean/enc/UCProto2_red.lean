import UCProto2
open Real Finset UCEntropy UCProto
-- RED: the abstract counting bound lowered by 1
example (n : ℕ) {Ω : Type*} [Fintype Ω] (W : Ω → ℝ) (hW : ∀ x, 0 ≤ W x) (hW1 : ∑ x, W x = 1)
    (X1 X2 : Ω → (Fin n → Bool)) (S : Finset (Fin n → Bool))
    (hS : ∀ x, W x ≠ 0 → (fun i => X1 x i && X2 x i) ∈ S)
    (T : ℕ → Type*) [∀ k, Fintype (T k)] [∀ k, DecidableEq (T k)] (F : (k : ℕ) → Ω → T k)
    (φ : (k : ℕ) → T k → (Fin k → Bool)) (hF : ∀ k x, pre n k (fun i => X1 x i && X2 x i) = φ k (F k x)) :
    ∑ k ∈ range n, condEnt W (fun x => co n k (fun i => X1 x i && X2 x i)) (F k) ≤ log S.card - 1 :=
  sumCond_le_log_card n W hW hW1 X1 X2 S hS T F φ hF
