import UCEntropy
open UCEntropy
/-- planted red: the reversed inequality H(g) ≤ H(g | f) must not check -/
theorem red {Ω β γ : Type*} [Fintype Ω] [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ] {p : Ω → ℝ}
    (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1) (g : Ω → β) (f : Ω → γ) : ent p g ≤ condEnt p g f :=
  condEnt_le_ent hp hp1 g f
