import UCProto

/-! UCProto2 (D2 step 23, 12 Dec 2026; hand-written): Lemma 5.1, ABSTRACT form of the counting step used for both
∑ U_i ≤ H and ∑ V_i ≤ H. On any finite probability space carrying two random absence vectors X1, X2 whose product
(AND) lies in the family S wherever the weight is positive, and any "information" variables F_k from which the prefix
C_{<k} of the product C = X1 ∧ X2 can be read off: ∑_{k<n} H(C_k | F_k) ≤ log |S|. With the binary form, if
P(C_k = 1 | F_k = f) = I_k(f) then H(C_k | F_k) = ∑_f P(F_k = f) h(I_k(f)) (`condEnt_eq_of_prob`). For ∑ V_i ≤ H take
F_k = (X1_{<k}, X2_{<k}, signs_{<k}) and I_k = I(Q¹_k, Q²_k) (the sign coupling); what is NOT yet in Lean is the
construction of that coupling (each copy has the law of A; the product-bit probability; the CIID property). -/

open Real Finset

namespace UCProto
open UCEntropy

theorem sumCond_le_log_card (n : ℕ) {Ω : Type*} [Fintype Ω] (W : Ω → ℝ) (hW : ∀ x, 0 ≤ W x) (hW1 : ∑ x, W x = 1)
    (X1 X2 : Ω → (Fin n → Bool)) (S : Finset (Fin n → Bool))
    (hS : ∀ x, W x ≠ 0 → (fun i => X1 x i && X2 x i) ∈ S)
    (T : ℕ → Type*) [∀ k, Fintype (T k)] [∀ k, DecidableEq (T k)] (F : (k : ℕ) → Ω → T k)
    (φ : (k : ℕ) → T k → (Fin k → Bool)) (hF : ∀ k x, pre n k (fun i => X1 x i && X2 x i) = φ k (F k x)) :
    ∑ k ∈ range n, condEnt W (fun x => co n k (fun i => X1 x i && X2 x i)) (F k) ≤ log S.card := by
  have hHC := ent_le_log_card' hW hW1 (fun x i => X1 x i && X2 x i) S hS
  have hchain := ent_chain_coords n hW hW1 (fun x i => X1 x i && X2 x i)
  have hstep : ∀ k, condEnt W (fun x => co n k (fun i => X1 x i && X2 x i)) (F k)
      ≤ condEnt W (fun x => co n k (fun i => X1 x i && X2 x i)) (fun x => pre n k (fun i => X1 x i && X2 x i)) := by
    intro k
    have hf : (fun x => pre n k (fun i => X1 x i && X2 x i)) = (fun x => φ k (F k x)) := funext (hF k)
    rw [hf]
    exact condEnt_comp_le hW _ (F k) (φ k)
  calc _ ≤ ∑ k ∈ range n, condEnt W (fun x => co n k (fun i => X1 x i && X2 x i))
        (fun x => pre n k (fun i => X1 x i && X2 x i)) := Finset.sum_le_sum (fun k _ => hstep k)
    _ = _ := hchain.symm
    _ ≤ log S.card := hHC

theorem condEnt_eq_of_prob {Ω γ : Type*} [Fintype Ω] [Fintype γ] [DecidableEq γ] (W : Ω → ℝ) (g : Ω → Bool)
    (F : Ω → γ) (I : γ → ℝ) (hI : ∀ f, law W F f ≠ 0 → law (restrict W g true) F f / law W F f = I f) :
    condEnt W g F = ∑ f, law W F f * binEntropy (I f) := by
  rw [condEnt_bool]
  apply sum_congr rfl; intro f _
  rcases eq_or_ne (law W F f) 0 with h | h
  · simp [h]
  · rw [hI f h]

end UCProto

#print axioms UCProto.sumCond_le_log_card
#print axioms UCProto.condEnt_eq_of_prob
