import UCThm62c2

/-! RED CONTROL for UCThm62c2 (D2 step 28): the proof script of `tc_identity` verbatim, with the planted false right side
TC n N p + 1. Must FAIL (rc=1). -/

open Real Finset

namespace UCThm62c2red
open UCEntropy UCProto UCCouple UCGap UCFibre UCThm62c UCThm62c2

theorem tc_identity_red {n N : ℕ} (hN : N ≤ n) {p : (Fin n → Bool) → ℝ} (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1) :
    ∑ k ∈ Ico N n, (∑ a : Fin N → Bool, law p (pre n N) a * binEntropy (pN n p N k a) - condEnt p (co n k) (pre n k))
      = TC n N p + 1 := by
  simp only [Eh_pN]
  have hs : ∑ k ∈ Ico N n, condEnt p (co n k) (pre n k)
      = ∑ k ∈ range n, condEnt p (co n k) (pre n k) - ∑ k ∈ range N, condEnt p (co n k) (pre n k) :=
    sum_Ico_eq_sub _ hN
  rw [sum_sub_distrib, hs, ← ent_pre_chain n hp hp1 n, ← ent_pre_chain n hp hp1 N]
  unfold TC; ring

end UCThm62c2red
