import UCCouple
import UCProfile

/-! UCCouple2 (D2 step 24, 12 Dec 2026; hand-written).
(1) `sumV_le_any_order`: ∑ V_k ≤ log |S| in EVERY coordinate order (reordered law).
(2) `thm62a`: Theorem 6.2 (a), both halves, in every order σ, for the uniform law on a union-closed family:
    H = ∑_k e_k = log |S|, ∑ U_k ≤ H, ∑ V_k ≤ H and ∑_k β_k ≤ 2 ε H with β_k = g_k + 2 (s_k - m + ε) e_k,
    g_k = U_k + q V_k - 2 s_k e_k (any reals s_k, q ≥ 0, 1 + q = 2m, any ε).
(3) `fibre_ineq`: the fibre inequality of Lemma 5.1 in fibre form. Place the first N coordinates first (S = prefix);
    for each prefix value a of positive mass, the conditioned family S_a = {ω ∈ S : A_<N(ω) = a} is product-closed and
    its uniform law is the conditional law; if its gaps g_k are ≥ 0 (Lemma 4.2 (a)), then
    ∑_{N ≤ k < n} (s_k - m) e_k(S_a) ≤ 0 (the coordinates before N carry no entropy in the fibre, `ent_ae_const`).
    `fibre_avg`: the P(A_<N = a)-weighted sum over all fibres is ≤ 0.
NOT here (PENDING): the identification e_k(S_a) = E[h(Q_k) | A_<N = a], s_k(S_a) = p_k(a) with the quantities of the
whole law, and Theorem 6.2 (c), (d). -/

open Real Finset

namespace UCCouple
open UCEntropy UCProto

theorem sumV_le_any_order (n : ℕ) (σ : Equiv.Perm (Fin n)) (p : (Fin n → Bool) → ℝ) (hp : ∀ ω, 0 ≤ p ω)
    (hp1 : ∑ ω, p ω = 1) (S : Finset (Fin n → Bool)) (hS : ∀ ω, p ω ≠ 0 → ω ∈ S)
    (hcl : ∀ a ∈ S, ∀ b ∈ S, (fun i => a i && b i) ∈ S) {δ : ℝ} (hδ0 : -1 ≤ δ) (hδ1 : δ ≤ 1) :
    ∑ k ∈ range n, V n (fun ν => p (fun i => ν (σ.symm i))) δ k ≤ log S.card := by
  set e : (Fin n → Bool) ≃ (Fin n → Bool) := Equiv.arrowCongr σ (Equiv.refl Bool) with he
  have hev : ∀ ν, p (fun i => ν (σ.symm i)) = p (e ν) := fun ν => congrArg p (funext fun i => by simp [he])
  have hinj : Function.Injective (fun ω : Fin n → Bool => fun i => ω (σ i)) := by
    intro a b h; funext i; have := congrFun h (σ.symm i); simpa using this
  have hcard : (S.image (fun ω : Fin n → Bool => fun i => ω (σ i))).card = S.card := card_image_of_injective _ hinj
  rw [← hcard]
  apply sumV_le_log_card n _ (fun ν => hp _) _ _ _ _ hδ0 hδ1
  · rw [← hp1]; exact Fintype.sum_equiv e _ _ hev
  · intro ν hν
    rw [mem_image]; exact ⟨_, hS _ hν, funext fun i => by simp⟩
  · intro a ha b hb
    rw [mem_image] at ha hb ⊢
    obtain ⟨a', ha', rfl⟩ := ha; obtain ⟨b', hb', rfl⟩ := hb
    exact ⟨_, hcl a' ha' b' hb', rfl⟩

lemma ent_id {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (p : Ω → ℝ) : ent p (fun ω => ω) = ∑ ω, negMulLog (p ω) := by
  unfold ent law
  apply sum_congr rfl; intro c _
  rw [Finset.filter_eq' univ c]; simp

lemma unif_facts (n : ℕ) (S : Finset (Fin n → Bool)) (hS : S.Nonempty) :
    let p : (Fin n → Bool) → ℝ := fun ω => if ω ∈ S then 1 / (S.card : ℝ) else 0
    (∀ ω, 0 ≤ p ω) ∧ (∑ ω, p ω = 1) ∧ (∀ ω, p ω ≠ 0 → ω ∈ S) := by
  intro p
  have hN : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
  refine ⟨?_, ?_, ?_⟩
  · intro ω; simp only [p]; split_ifs <;> positivity
  · simp only [p]; rw [Finset.sum_ite_mem, Finset.univ_inter, sum_const, nsmul_eq_mul]; field_simp
  · intro ω hω; by_contra h; exact hω (by simp [p, h])

/-- THEOREM 6.2 (a), both halves, in every order σ. -/
theorem thm62a (n : ℕ) (S : Finset (Fin n → Bool)) (hS : S.Nonempty)
    (hcl : ∀ a ∈ S, ∀ b ∈ S, (fun i => a i && b i) ∈ S) (σ : Equiv.Perm (Fin n)) {δ : ℝ} (hδ0 : -1 ≤ δ) (hδ1 : δ ≤ 1)
    (q m ε : ℝ) (hq : 0 ≤ q) (hm : 1 + q = 2 * m) (s : ℕ → ℝ) :
    let p : (Fin n → Bool) → ℝ := fun ω => if ω ∈ S then 1 / (S.card : ℝ) else 0
    let p' : (Fin n → Bool) → ℝ := fun ν => p (fun i => ν (σ.symm i))
    ∑ k ∈ range n, condEnt p' (co n k) (pre n k) = log S.card ∧
    ∑ k ∈ range n, U n p' k ≤ log S.card ∧ ∑ k ∈ range n, V n p' δ k ≤ log S.card ∧
    ∑ k ∈ range n, (U n p' k + q * V n p' δ k - 2 * s k * condEnt p' (co n k) (pre n k)
        + 2 * (s k - m + ε) * condEnt p' (co n k) (pre n k)) ≤ 2 * ε * log S.card := by
  intro p p'
  obtain ⟨hp, hp1, hsupp⟩ := unif_facts n S hS
  set e : (Fin n → Bool) ≃ (Fin n → Bool) := Equiv.arrowCongr σ (Equiv.refl Bool) with he
  have hev : ∀ ν, p' ν = p (e ν) := fun ν => congrArg p (funext fun i => by simp [he])
  have hp' : ∀ ν, 0 ≤ p' ν := fun ν => hp _
  have hp'1 : ∑ ν, p' ν = 1 := by rw [← hp1]; exact Fintype.sum_equiv e _ _ hev
  have hU : ∑ k ∈ range n, U n p' k ≤ log S.card := UCProfile.sumU_le_any_order n σ p hp hp1 S hsupp hcl
  have hV : ∑ k ∈ range n, V n p' δ k ≤ log S.card := sumV_le_any_order n σ p hp hp1 S hsupp hcl hδ0 hδ1
  have hH : ∑ k ∈ range n, condEnt p' (co n k) (pre n k) = log S.card := by
    have h1 : ent p' (fun ω => ω) = ∑ k ∈ range n, condEnt p' (co n k) (pre n k) :=
      ent_chain_coords n hp' hp'1 (fun ω => ω)
    have h2 : ent p' (fun ω => ω) = ent p (fun ω => ω) := by
      rw [ent_id, ent_id]; exact Fintype.sum_equiv e _ _ (fun ν => by rw [hev])
    rw [← h1, h2]; exact ent_uniform_on n S hS
  refine ⟨hH, hU, hV, ?_⟩
  have hsplit : ∑ k ∈ range n, (U n p' k + q * V n p' δ k - 2 * s k * condEnt p' (co n k) (pre n k)
        + 2 * (s k - m + ε) * condEnt p' (co n k) (pre n k))
      = ∑ k ∈ range n, U n p' k + q * ∑ k ∈ range n, V n p' δ k
        + (2 * ε - 2 * m) * ∑ k ∈ range n, condEnt p' (co n k) (pre n k) := by
    rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    apply sum_congr rfl; intro k _; ring
  rw [hsplit, hH]
  have h3 : q * ∑ k ∈ range n, V n p' δ k ≤ q * log S.card := mul_le_mul_of_nonneg_left hV hq
  have h4 : (1 + q - 2 * m) * log S.card = 0 := by rw [show 1 + q - 2 * m = 0 by linarith]; ring
  linarith

/-- an almost surely constant variable has zero entropy -/
lemma ent_ae_const {Ω β : Type*} [Fintype Ω] [Fintype β] [DecidableEq β] {p : Ω → ℝ} (hp1 : ∑ ω, p ω = 1)
    (g : Ω → β) (c : β) (hc : ∀ ω, p ω ≠ 0 → g ω = c) : ent p g = 0 := by
  have hl : ∀ b, law p g b = if b = c then 1 else 0 := by
    intro b; unfold law
    split_ifs with hb
    · subst hb; rw [← hp1, sum_filter]; apply sum_congr rfl; intro ω _
      split_ifs with h
      · rfl
      · by_contra hne; exact h (hc ω (fun h0 => hne h0.symm))
    · apply sum_eq_zero; intro ω hω
      simp only [mem_filter, mem_univ, true_and] at hω
      by_contra hne; exact hb (hω.symm.trans (hc ω hne))
  unfold ent; simp only [hl]
  apply sum_eq_zero; intro b _; split_ifs <;> simp

/-- THE FIBRE INEQUALITY (Lemma 5.1, last part), fibre form; the gaps g_k ≥ 0 of the fibre are Lemma 4.2 (a). -/
theorem fibre_ineq (n N : ℕ) (hN : N ≤ n) (S : Finset (Fin n → Bool))
    (hcl : ∀ a ∈ S, ∀ b ∈ S, (fun i => a i && b i) ∈ S) (a : Fin N → Bool)
    (ha : (S.filter (fun ω => pre n N ω = a)).Nonempty) {δ : ℝ} (hδ0 : -1 ≤ δ) (hδ1 : δ ≤ 1)
    (q m : ℝ) (hq : 0 ≤ q) (hm : 1 + q = 2 * m) (s : ℕ → ℝ) :
    let Sa := S.filter (fun ω => pre n N ω = a)
    let pa : (Fin n → Bool) → ℝ := fun ω => if ω ∈ Sa then 1 / (Sa.card : ℝ) else 0
    (∀ k ∈ range n, 0 ≤ U n pa k + q * V n pa δ k - 2 * s k * condEnt pa (co n k) (pre n k)) →
    ∑ k ∈ Ico N n, (s k - m) * condEnt pa (co n k) (pre n k) ≤ 0 := by
  intro Sa pa hg
  have hclA : ∀ x ∈ Sa, ∀ y ∈ Sa, (fun i => x i && y i) ∈ Sa := by
    intro x hx y hy
    simp only [Sa, mem_filter] at hx hy ⊢
    refine ⟨hcl x hx.1 y hy.1, ?_⟩
    rw [pre_and, hx.2, hy.2]; funext j; simp
  obtain ⟨hpa, hpa1, hsupp⟩ := unif_facts n Sa ha
  have hb := budget41 n Sa ha hclA hδ0 hδ1 q m hq hm s
  have hgsum : 0 ≤ ∑ k ∈ range n, (U n pa k + q * V n pa δ k - 2 * s k * condEnt pa (co n k) (pre n k)) :=
    sum_nonneg hg
  have hall : ∑ k ∈ range n, (s k - m) * condEnt pa (co n k) (pre n k) ≤ 0 := by
    have : ∑ k ∈ range n, (U n pa k + q * V n pa δ k - 2 * s k * condEnt pa (co n k) (pre n k))
        + 2 * ∑ k ∈ range n, (s k - m) * condEnt pa (co n k) (pre n k) ≤ 0 := hb
    linarith
  have hzero : ∀ k ∈ range N, (s k - m) * condEnt pa (co n k) (pre n k) = 0 := by
    intro k hk
    have hkN : k < N := mem_range.mp hk
    have hkn : k < n := lt_of_lt_of_le hkN hN
    have hc : ∀ ω, pa ω ≠ 0 → co n k ω = a ⟨k, hkN⟩ := by
      intro ω hω
      have hmem := hsupp ω hω
      simp only [Sa, mem_filter] at hmem
      have := congrFun hmem.2 ⟨k, hkN⟩
      simp only [pre, co, dif_pos hkn] at this ⊢
      exact this
    have h0 := ent_ae_const hpa1 (co n k) (a ⟨k, hkN⟩) hc
    have h1 := condEnt_le_ent hpa hpa1 (co n k) (pre n k)
    have h2 := condEnt_nonneg hpa (co n k) (pre n k)
    rw [show condEnt pa (co n k) (pre n k) = 0 by linarith, mul_zero]
  rw [← sum_range_add_sum_Ico _ hN, sum_eq_zero hzero, zero_add] at hall
  exact hall

/-- the fibre inequality averaged over the fibres with any nonnegative weights (the paper: P(A_<N = a)) -/
theorem fibre_avg (n N : ℕ) (hN : N ≤ n) (S : Finset (Fin n → Bool))
    (hcl : ∀ a ∈ S, ∀ b ∈ S, (fun i => a i && b i) ∈ S) {δ : ℝ} (hδ0 : -1 ≤ δ) (hδ1 : δ ≤ 1)
    (q m : ℝ) (hq : 0 ≤ q) (hm : 1 + q = 2 * m) (s : (Fin N → Bool) → ℕ → ℝ) (w : (Fin N → Bool) → ℝ)
    (hw : ∀ a, 0 ≤ w a) (A : Finset (Fin N → Bool)) (hA : ∀ a ∈ A, (S.filter (fun ω => pre n N ω = a)).Nonempty)
    (hg : ∀ a ∈ A, ∀ k ∈ range n,
      let pa : (Fin n → Bool) → ℝ := fun ω => if ω ∈ S.filter (fun ω => pre n N ω = a)
        then 1 / ((S.filter (fun ω => pre n N ω = a)).card : ℝ) else 0
      0 ≤ U n pa k + q * V n pa δ k - 2 * s a k * condEnt pa (co n k) (pre n k)) :
    ∑ a ∈ A, w a * ∑ k ∈ Ico N n, (s a k - m) * condEnt (fun ω => if ω ∈ S.filter (fun ω => pre n N ω = a)
        then 1 / ((S.filter (fun ω => pre n N ω = a)).card : ℝ) else 0) (co n k) (pre n k) ≤ 0 := by
  apply sum_nonpos; intro a ha
  exact mul_nonpos_of_nonneg_of_nonpos (hw a)
    (fibre_ineq n N hN S hcl a (hA a ha) hδ0 hδ1 q m hq hm (s a) (hg a ha))

end UCCouple

#print axioms UCCouple.sumV_le_any_order
#print axioms UCCouple.thm62a
#print axioms UCCouple.fibre_ineq
#print axioms UCCouple.fibre_avg
