import UCOrder

/-! UCOrder_red (D2 step 33): planted error. The first g coordinates of the order σ are claimed to carry the entropy of
the (g+1)-prefix S (g+1) σ; the same proof as UCOrder.ent_pre must be refused (hG fails at the coordinate σ g). -/

open Real Finset
namespace UCOrder
open UCEntropy UCProto

theorem ent_pre_bad {n : ℕ} (σ : Equiv.Perm (Fin n)) {p : (Fin n → Bool) → ℝ} (hp : ∀ ω, 0 ≤ p ω) (g : ℕ) :
    ent (pσ σ p) (pre n g) = fH p (UCPrefixLaw.S (g + 1) σ) := by
  rw [ent_tr]
  unfold fH
  refine ent_congr hp (fun ω => pre n g (rv σ ω)) (mask (UCPrefixLaw.S (g + 1) σ))
    (fun a i => if h : ((σ.symm i : Fin n) : ℕ) < g then a ⟨_, h⟩ else false)
    (fun m j => if h : (j : ℕ) < n then m (σ ⟨j, h⟩) else false) ?_ ?_
  · intro ω; funext i
    simp only [mask, UCPrefixLaw.mem_S]
    split_ifs with h1 <;> first | rfl | simp [pre, rv]
  · intro ω; funext j
    simp only [pre, rv, mask]
    split_ifs with h1 h2 <;> first | rfl | exact absurd ((UCPrefixLaw.mem_S (g + 1) σ _).2 (by simp)) h2

end UCOrder
