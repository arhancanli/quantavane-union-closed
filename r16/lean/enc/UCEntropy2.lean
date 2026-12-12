import UCEntropy

/-! UCEntropy2 (D2 step 22, 12 Dec 2026; hand-written): relabelling invariance, data processing, and the n-step chain
rule (telescoping over prefixes), on top of UCEntropy. Prefix types may depend on the step (e.g. Fin k → Bool). -/

open Real Finset

namespace UCEntropy

variable {Ω : Type*} [Fintype Ω]

section
variable {β γ δ : Type*} [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ] [Fintype δ] [DecidableEq δ]

lemma law_equiv (p : Ω → ℝ) (F : Ω → γ) (σ : γ ≃ δ) (d : δ) :
    law p (fun ω => σ (F ω)) d = law p F (σ.symm d) := by
  unfold law; congr 1; ext ω; simp [Equiv.apply_eq_iff_eq_symm_apply]

/-- relabelling the values by a bijection does not change the entropy -/
theorem ent_equiv (p : Ω → ℝ) (F : Ω → γ) (σ : γ ≃ δ) : ent p (fun ω => σ (F ω)) = ent p F := by
  unfold ent; simp only [law_equiv]
  exact Equiv.sum_comp σ.symm (fun c => negMulLog (law p F c))

/-- H(e ∘ G | G) = 0 -/
theorem condEnt_fun (p : Ω → ℝ) (G : Ω → γ) (e : γ → β) : condEnt p (fun ω => e (G ω)) G = 0 := by
  unfold condEnt
  apply Finset.sum_eq_zero; intro c _
  have hr : ∀ b, law (restrict p (fun ω => e (G ω)) b) G c = if e c = b then law p G c else 0 := by
    intro b; unfold law restrict
    split_ifs with hb
    · apply sum_congr rfl; intro ω hω
      simp only [mem_filter, mem_univ, true_and] at hω; simp [hω, hb]
    · apply sum_eq_zero; intro ω hω
      simp only [mem_filter, mem_univ, true_and] at hω; simp [hω, hb]
  simp only [hr]
  rcases eq_or_ne (law p G c) 0 with h | h
  · simp [h]
  · apply mul_eq_zero_of_right; apply sum_eq_zero; intro b _
    split_ifs <;> simp [h]

theorem ent_const {p : Ω → ℝ} (hp1 : ∑ ω, p ω = 1) (c0 : γ) : ent p (fun _ => c0) = 0 := by
  unfold ent; apply sum_eq_zero; intro c _
  unfold law
  by_cases h : c0 = c
  · subst h; simp [hp1]
  · simp [h]

/-- data processing: H(e ∘ G) ≤ H(G) -/
theorem ent_comp_le {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω) (G : Ω → γ) (e : γ → β) :
    ent p (fun ω => e (G ω)) ≤ ent p G := by
  have h1 := chain_rule hp G (fun ω => e (G ω))
  rw [condEnt_fun, add_zero] at h1
  have h2 := chain_rule hp (fun ω => e (G ω)) G
  have h3 : ent p (fun ω => (e (G ω), G ω)) = ent p (fun ω => (G ω, e (G ω))) :=
    ent_equiv p (fun ω => (G ω, e (G ω))) (Equiv.prodComm γ β)
  have h4 := condEnt_nonneg hp G (fun ω => e (G ω))
  linarith

/-- variables that are functions of each other have the same entropy -/
theorem ent_congr {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω) (F : Ω → γ) (G : Ω → β) (e : γ → β) (e' : β → γ)
    (hG : ∀ ω, G ω = e (F ω)) (hF : ∀ ω, F ω = e' (G ω)) : ent p F = ent p G := by
  have a : G = fun ω => e (F ω) := funext hG
  have b : F = fun ω => e' (G ω) := funext hF
  apply le_antisymm
  · exact (congrArg (ent p) b).trans_le (ent_comp_le hp G e')
  · exact (congrArg (ent p) a).trans_le (ent_comp_le hp F e)

/-- n-STEP CHAIN RULE: if prefix k+1 and (prefix k, A k) determine each other and prefix 0 is constant, then
H(prefix n) = ∑_{k<n} H(A k | prefix k). -/
theorem chain_telescope {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1)
    (P : ℕ → Type*) [∀ k, Fintype (P k)] [∀ k, DecidableEq (P k)]
    (pre : (k : ℕ) → Ω → P k) (A : ℕ → Ω → β)
    (e : (k : ℕ) → P k × β → P (k + 1)) (r : (k : ℕ) → P (k + 1) → P k × β)
    (he : ∀ k ω, pre (k + 1) ω = e k (pre k ω, A k ω)) (hr : ∀ k ω, (pre k ω, A k ω) = r k (pre (k + 1) ω))
    (h0 : ∀ ω ω', pre 0 ω = pre 0 ω') :
    ∀ n, ent p (pre n) = ∑ k ∈ range n, condEnt p (A k) (pre k) := by
  intro n
  induction n with
  | zero =>
    simp only [range_zero, sum_empty]
    by_cases hΩ : Nonempty Ω
    · obtain ⟨ω0⟩ := hΩ
      have hc : pre 0 = fun _ => pre 0 ω0 := funext (fun ω => h0 ω ω0)
      rw [hc]; exact ent_const hp1 _
    · exfalso
      rw [not_nonempty_iff] at hΩ
      rw [Finset.univ_eq_empty, sum_empty] at hp1
      exact zero_ne_one hp1
  | succ k ih =>
    rw [sum_range_succ, ← ih, ← chain_rule hp (pre k) (A k)]
    exact ent_congr hp (pre (k + 1)) (fun ω => (pre k ω, A k ω)) (r k) (e k) (fun ω => hr k ω) (fun ω => he k ω)

end

/-- uniform weights, identity variable: H = log |Ω| -/
theorem ent_id_uniform [DecidableEq Ω] [Nonempty Ω] :
    ent (fun _ : Ω => 1 / (Fintype.card Ω : ℝ)) (fun ω => ω) = log (Fintype.card Ω) := by
  have hN : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  have hl : ∀ c : Ω, law (fun _ : Ω => 1 / (Fintype.card Ω : ℝ)) (fun ω => ω) c = 1 / Fintype.card Ω := by
    intro c; unfold law; rw [Finset.filter_eq']; simp
  unfold ent; simp only [hl, sum_const, card_univ, nsmul_eq_mul]
  rw [negMulLog_def]; simp only [one_div, Real.log_inv]
  rw [show (Fintype.card Ω : ℝ) * (-(Fintype.card Ω : ℝ)⁻¹ * -log (Fintype.card Ω)) =
    ((Fintype.card Ω : ℝ) * (Fintype.card Ω : ℝ)⁻¹) * log (Fintype.card Ω) by ring, mul_inv_cancel₀ hN.ne', one_mul]

end UCEntropy

#print axioms UCEntropy.ent_equiv
#print axioms UCEntropy.condEnt_fun
#print axioms UCEntropy.ent_comp_le
#print axioms UCEntropy.ent_congr
#print axioms UCEntropy.chain_telescope
#print axioms UCEntropy.ent_id_uniform
