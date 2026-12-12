import UCBracket
/-! RED for UCBracket: the bracket sum with the WRONG sign (claims the G-side is at least +Σ brk). Same proof; must fail. -/
open Real Finset
namespace UCBracket_red
open UCEntropy UCProto UCThm62d2 UCOrder UCBracket
theorem red {n : ℕ} (σ : Equiv.Perm (Fin n)) {N : ℕ} (hN : N ≤ n) {p : (Fin n → Bool) → ℝ}
    (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1) (C : ℝ) (R : ℝ → ℝ) (D bm m : ℝ) :
    ∑ k ∈ range n, brk n (pσ σ p) C R D bm m k ≤
      ∑ k ∈ Ico N n, aT n (pσ σ p) C R m k
        + D * (fH p univ - fH p (UCPrefixLaw.S N σ)) - bm * ((n : ℝ) - (UCPrefixLaw.S N σ).card) := by
  have h := real_bracket σ hN hp hp1 C R D bm m
  linarith
end UCBracket_red
