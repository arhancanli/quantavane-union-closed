import UCGap

/-! UCFibre (D2 step 26, 12 Dec 2026; hand-written): the FIBRE IDENTIFICATION of Lemma 5.1 (last part) for the whole law.
For the uniform law p on a family S and a prefix value a of the first N coordinates, the law conditioned on A_<N = a
(`cond`) is the uniform law on the fibre S_a (`cond_unif`); for N ≤ k ≤ n its conditional probabilities are those of the
whole law (`Q_cond`), its abundance is p_k(a) = P(A_k = 1 | A_<N = a) (`sQ_cond`), and P(a) e_k(S_a) = ∑ over the
k-prefixes above a of P(b) h(Q_k(b)) (`fibre_e`). Averaging (`fibre_whole`):
  ∑_a P(a) (s_k(S_a) - m) e_k(S_a) = E[(p_k - m) h(Q_k)].
Hence (`lemma51_fibre`), for a union-closed S and F ≥ 0 on the square: ∑_{N ≤ k < n} E[(p_k - m) h(Q_k)] ≤ 0. -/

open Real Finset

namespace UCFibre
open UCEntropy UCProto UCCouple UCGap

section cond
variable {Ω α β : Type*} [Fintype Ω] [DecidableEq α] [DecidableEq β]

lemma law_condN (p r : Ω → ℝ) (A : Ω → α) (a : α) (B : Ω → β) (pr : β → α) (hAB : ∀ ω, A ω = pr (B ω)) (b : β) :
    law (fun ω => if A ω = a then r ω / law p A a else 0) B b = if pr b = a then law r B b / law p A a else 0 := by
  unfold law
  split_ifs with hb
  · rw [sum_div]; apply sum_congr rfl; intro ω hω
    simp only [mem_filter, mem_univ, true_and] at hω
    have hA : A ω = a := by rw [hAB, hω, hb]
    simp only [hA, ↓reduceIte]
  · apply sum_eq_zero; intro ω hω
    simp only [mem_filter, mem_univ, true_and] at hω
    have hA : ¬ A ω = a := by rw [hAB, hω]; exact hb
    simp only [hA, ↓reduceIte]

lemma restrict_condN (p r : Ω → ℝ) (A : Ω → α) (a : α) (g : Ω → Bool) :
    UCEntropy.restrict (fun ω => if A ω = a then r ω / law p A a else 0) g true
      = fun ω => if A ω = a then UCEntropy.restrict r g true ω / law p A a else 0 := by
  funext ω; simp only [UCEntropy.restrict]
  by_cases h1 : g ω = true <;> by_cases h2 : A ω = a <;> simp [h1, h2]

end cond

lemma pre_pre {n k N : ℕ} (hNk : N ≤ k) (hkn : k ≤ n) (ω : Fin n → Bool) : pre n N ω = pre k N (pre n k ω) := by
  funext j
  have h1 : (j : ℕ) < k := lt_of_lt_of_le j.2 hNk
  have h2 : (j : ℕ) < n := lt_of_lt_of_le h1 hkn
  simp [pre, h1, h2]

/-- the law conditioned on A_<N = a -/
noncomputable def condL (n N : ℕ) (p : (Fin n → Bool) → ℝ) (a : Fin N → Bool) : (Fin n → Bool) → ℝ :=
  fun ω => if pre n N ω = a then p ω / law p (pre n N) a else 0

/-- p_k(a) = P(A_k = 1 | A_<N = a) -/
noncomputable def pN (n : ℕ) (p : (Fin n → Bool) → ℝ) (N k : ℕ) (a : Fin N → Bool) : ℝ :=
  law (UCEntropy.restrict p (co n k) true) (pre n N) a / law p (pre n N) a

lemma cond_nonneg {n N : ℕ} {p : (Fin n → Bool) → ℝ} (hp : ∀ ω, 0 ≤ p ω) (a : Fin N → Bool) :
    ∀ ω, 0 ≤ condL n N p a ω := by
  intro ω; unfold condL; split_ifs
  · exact div_nonneg (hp ω) (law_nonneg hp _ _)
  · exact le_refl 0

theorem Q_cond {n N k : ℕ} (hNk : N ≤ k) (hkn : k ≤ n) (p : (Fin n → Bool) → ℝ) (a : Fin N → Bool)
    (hP : law p (pre n N) a ≠ 0) (b : Fin k → Bool) (hb : pre k N b = a) : Q n (condL n N p a) k b = Q n p k b := by
  unfold Q condL
  rw [restrict_condN, law_condN p (UCEntropy.restrict p (co n k) true) (pre n N) a (pre n k) (pre k N) (pre_pre hNk hkn) b,
    law_condN p p (pre n N) a (pre n k) (pre k N) (pre_pre hNk hkn) b, if_pos hb, if_pos hb,
    div_div_div_cancel_right₀ hP]

theorem sQ_cond {n N k : ℕ} (p : (Fin n → Bool) → ℝ) (hp : ∀ ω, 0 ≤ p ω) (a : Fin N → Bool) :
    sQ n (condL n N p a) k = pN n p N k a := by
  rw [sQ_eq n _ (cond_nonneg hp a) k]
  unfold pN condL
  set P := law p (pre n N) a
  unfold law UCEntropy.restrict
  rw [sum_filter, sum_filter, sum_div]
  apply sum_congr rfl; intro ω _
  split_ifs <;> simp

theorem fibre_e {n N k : ℕ} (hNk : N ≤ k) (hkn : k ≤ n) (p : (Fin n → Bool) → ℝ) (a : Fin N → Bool)
    (hP : law p (pre n N) a ≠ 0) :
    law p (pre n N) a * condEnt (condL n N p a) (co n k) (pre n k)
      = ∑ b : Fin k → Bool, if pre k N b = a then law p (pre n k) b * binEntropy (Q n p k b) else 0 := by
  rw [e_eq, mul_sum]; apply sum_congr rfl; intro b _
  have hl := law_condN p p (pre n N) a (pre n k) (pre k N) (pre_pre hNk hkn) b
  have hc : law (condL n N p a) (pre n k) b = if pre k N b = a then law p (pre n k) b / law p (pre n N) a else 0 := hl
  rw [hc]
  split_ifs with hb
  · rw [Q_cond hNk hkn p a hP b hb]; field_simp
  · simp

lemma law_le_pre {n N k : ℕ} (hNk : N ≤ k) (hkn : k ≤ n) {p : (Fin n → Bool) → ℝ} (hp : ∀ ω, 0 ≤ p ω)
    (b : Fin k → Bool) : law p (pre n k) b ≤ law p (pre n N) (pre k N b) := by
  unfold law
  apply sum_le_sum_of_subset_of_nonneg
  · intro ω; simp only [mem_filter, mem_univ, true_and]; intro h; rw [pre_pre hNk hkn, h]
  · intros; exact hp _

/-- the fibre averages are the whole-law quantities: ∑_a P(a)(s_k(S_a) - m) e_k(S_a) = E[(p_k - m) h(Q_k)] -/
theorem fibre_whole {n N k : ℕ} (hNk : N ≤ k) (hkn : k ≤ n) (p : (Fin n → Bool) → ℝ) (hp : ∀ ω, 0 ≤ p ω) (m : ℝ) :
    ∑ a : Fin N → Bool, (if law p (pre n N) a = 0 then 0 else
      law p (pre n N) a * ((sQ n (condL n N p a) k - m) * condEnt (condL n N p a) (co n k) (pre n k)))
      = ∑ b : Fin k → Bool, law p (pre n k) b * (pN n p N k (pre k N b) - m) * binEntropy (Q n p k b) := by
  have hterm : ∀ a : Fin N → Bool, (if law p (pre n N) a = 0 then 0 else
      law p (pre n N) a * ((sQ n (condL n N p a) k - m) * condEnt (condL n N p a) (co n k) (pre n k)))
      = ∑ b : Fin k → Bool, if pre k N b = a then
          law p (pre n k) b * (pN n p N k (pre k N b) - m) * binEntropy (Q n p k b) else 0 := by
    intro a
    split_ifs with hP
    · symm; apply sum_eq_zero; intro b _; split_ifs with hb
      · have h1 := law_le_pre hNk hkn hp b
        have h0 := law_nonneg hp (pre n k) b
        rw [hb, hP] at h1
        rw [show law p (pre n k) b = 0 by linarith]; ring
      · rfl
    · rw [show law p (pre n N) a * ((sQ n (condL n N p a) k - m) * condEnt (condL n N p a) (co n k) (pre n k))
          = (sQ n (condL n N p a) k - m) * (law p (pre n N) a * condEnt (condL n N p a) (co n k) (pre n k)) by ring,
        fibre_e hNk hkn p a hP, mul_sum, sQ_cond p hp a]
      apply sum_congr rfl; intro b _
      split_ifs with hb
      · rw [hb]; ring
      · ring
  rw [sum_congr rfl (fun a _ => hterm a), sum_comm]
  apply sum_congr rfl; intro b _
  simp

/-- the uniform law on a finite family -/
noncomputable def unif {n : ℕ} (S : Finset (Fin n → Bool)) : (Fin n → Bool) → ℝ :=
  fun ω => if ω ∈ S then 1 / (S.card : ℝ) else 0

lemma law_unif {n : ℕ} (S : Finset (Fin n → Bool)) (N : ℕ) (a : Fin N → Bool) :
    law (unif S) (pre n N) a = ((S.filter (fun ω => pre n N ω = a)).card : ℝ) / S.card := by
  unfold law unif
  rw [sum_filter]
  have h : ∀ ω, (if pre n N ω = a then (if ω ∈ S then 1 / (S.card : ℝ) else 0) else 0)
      = if ω ∈ S.filter (fun ω => pre n N ω = a) then 1 / (S.card : ℝ) else 0 := by
    intro ω; by_cases h1 : pre n N ω = a <;> by_cases h2 : ω ∈ S <;> simp [h1, h2]
  rw [sum_congr rfl (fun ω _ => h ω), sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul]; ring

lemma cond_unif {n : ℕ} (S : Finset (Fin n → Bool)) (hS : S.Nonempty) (N : ℕ) (a : Fin N → Bool)
    (hSa : (S.filter (fun ω => pre n N ω = a)).Nonempty) :
    condL n N (unif S) a = fun ω => if ω ∈ S.filter (fun ω => pre n N ω = a)
      then 1 / ((S.filter (fun ω => pre n N ω = a)).card : ℝ) else 0 := by
  have c1 : (S.card : ℝ) ≠ 0 := by have := hS.card_pos; positivity
  have c2 : ((S.filter (fun ω => pre n N ω = a)).card : ℝ) ≠ 0 := by have := hSa.card_pos; positivity
  funext ω; unfold condL; rw [law_unif]; unfold unif
  by_cases h1 : pre n N ω = a <;> by_cases h2 : ω ∈ S <;> simp [h1, h2]
  all_goals field_simp

/-- LEMMA 5.1, LAST PART, for the whole law: with the first N coordinates placed first,
∑_{N ≤ k < n} E[(p_k - m) h(Q_k)] ≤ 0 for every union-closed S (F ≥ 0 on the square, as in `coord_gap`). -/
theorem lemma51_fibre (n N : ℕ) (hN : N ≤ n) (S : Finset (Fin n → Bool)) (hS : S.Nonempty)
    (hcl : ∀ a ∈ S, ∀ b ∈ S, (fun i => a i && b i) ∈ S) {δ : ℝ} (hδ0 : -1 ≤ δ) (hδ1 : δ ≤ 1) (hτ : δ ^ 2 ≤ 1 / 2)
    {L : ℝ} (hL : 0 < L) (q m : ℝ) (hq : 0 ≤ q) (hm : 1 + q = 3 * m)
    (hF : ∀ x y : ℝ, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
      0 ≤ binEntropy (x * y) + q * L * UCJ.phi (δ ^ 2) L x * UCJ.phi (δ ^ 2) L y - y * binEntropy x - x * binEntropy y) :
    ∑ k ∈ Ico N n, ∑ b : Fin k → Bool,
      law (unif S) (pre n k) b * (pN n (unif S) N k (pre k N b) - m) * binEntropy (Q n (unif S) k b) ≤ 0 := by
  obtain ⟨hp, _, _⟩ := unif_facts n S hS
  have hp' : ∀ ω, 0 ≤ unif S ω := hp
  rw [sum_congr rfl (fun k hk => (fibre_whole (mem_Ico.mp hk).1 (mem_Ico.mp hk).2.le (unif S) hp' m).symm), sum_comm]
  apply sum_nonpos; intro a _
  by_cases hP : law (unif S) (pre n N) a = 0
  · simp [hP]
  · simp only [hP, ↓reduceIte]
    rw [← mul_sum]
    apply mul_nonpos_of_nonneg_of_nonpos (law_nonneg hp' _ _)
    have hSa : (S.filter (fun ω => pre n N ω = a)).Nonempty := by
      by_contra hne
      rw [not_nonempty_iff_eq_empty] at hne
      apply hP; rw [law_unif, hne, card_empty]; simp
    rw [cond_unif S hS N a hSa]
    exact fibre_ineq_uncond n N hN S hcl a hSa hδ0 hδ1 hτ hL q m hq hm hF

end UCFibre

#print axioms UCFibre.Q_cond
#print axioms UCFibre.sQ_cond
#print axioms UCFibre.fibre_e
#print axioms UCFibre.fibre_whole
#print axioms UCFibre.cond_unif
#print axioms UCFibre.lemma51_fibre
