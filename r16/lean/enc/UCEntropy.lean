import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Algebra.BigOperators.Field

/-! UCEntropy (D2 step 22, 12 Dec 2026; hand-written): finite Shannon entropy, reusable.
A finite probability space is a Fintype `Ω` with weights `p : Ω → ℝ` (p ≥ 0, ∑ p = 1); a random variable is any
function `f : Ω → γ` into a Fintype. Natural logarithms (nats), via `Real.negMulLog`.
  law p f c          = P(f = c)
  restrict p g b     = the weights p restricted to the event {g = b}
  ent p g            = H(g)       = ∑_b negMulLog P(g = b)
  condEnt p g f      = H(g | f)   = ∑_c P(f = c) ∑_b negMulLog (P(g = b, f = c) / P(f = c))
Proved here (standard axioms only): nonnegativity of H and H(·|·); the chain rule H(f, g) = H(f) + H(g | f);
conditioning on a coarser variable can only raise conditional entropy, H(g | f) ≤ H(g | φ ∘ f) (perspective Jensen for the
concave negMulLog), hence H(g | f, k) ≤ H(g | f) and H(g | f) ≤ H(g); subadditivity H(f, g) ≤ H(f) + H(g); the support
bound H(g) ≤ log |S| when g takes values in S; and the binary form H(g | f) = ∑_c P(f = c) h(P(g = 1 | f = c)) for a
Bool-valued g (h = Real.binEntropy). These are the entropy facts used by the union-closed reduction (Sec. 4.2 (4.1),
(4.2): H(A¹A²) ≤ log|F|, chain rule, conditioning on the two separate prefixes is finer than on their product,
e_i = H(A_i | A_<i) = E h(Q_i)). Not here yet: the n-coordinate chain rule (induction over prefixes). -/

open Real Finset

namespace UCEntropy

variable {Ω : Type*} [Fintype Ω]

noncomputable def law (p : Ω → ℝ) {γ : Type*} [DecidableEq γ] (F : Ω → γ) (c : γ) : ℝ :=
  ∑ ω ∈ univ.filter (fun ω => F ω = c), p ω

noncomputable def restrict (p : Ω → ℝ) {β : Type*} [DecidableEq β] (g : Ω → β) (b : β) : Ω → ℝ :=
  fun ω => if g ω = b then p ω else 0

noncomputable def ent (p : Ω → ℝ) {β : Type*} [Fintype β] [DecidableEq β] (g : Ω → β) : ℝ :=
  ∑ b, negMulLog (law p g b)

noncomputable def condEnt (p : Ω → ℝ) {β γ : Type*} [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ]
    (g : Ω → β) (f : Ω → γ) : ℝ :=
  ∑ c, law p f c * ∑ b, negMulLog (law (restrict p g b) f c / law p f c)

section
variable {β γ δ : Type*} [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ] [Fintype δ] [DecidableEq δ]

lemma law_nonneg {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω) (F : Ω → γ) (c : γ) : 0 ≤ law p F c :=
  sum_nonneg (fun ω _ => hp ω)

lemma restrict_nonneg {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω) (g : Ω → β) (b : β) : ∀ ω, 0 ≤ restrict p g b ω := by
  intro ω; unfold restrict; split_ifs
  · exact hp ω
  · exact le_rfl

lemma law_sum (p : Ω → ℝ) (F : Ω → γ) : ∑ c, law p F c = ∑ ω, p ω := by
  unfold law; exact Finset.sum_fiberwise univ F p

lemma law_restrict_sum (p : Ω → ℝ) (g : Ω → β) (f : Ω → γ) (c : γ) :
    ∑ b, law (restrict p g b) f c = law p f c := by
  unfold law restrict
  rw [Finset.sum_comm]
  apply sum_congr rfl; intro ω _
  simp

lemma law_restrict_le {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω) (g : Ω → β) (f : Ω → γ) (c : γ) (b : β) :
    law (restrict p g b) f c ≤ law p f c := by
  rw [← law_restrict_sum p g f c]
  exact single_le_sum (f := fun b => law (restrict p g b) f c)
    (fun b _ => law_nonneg (restrict_nonneg hp g b) f c) (mem_univ b)

lemma law_pair (p : Ω → ℝ) (f : Ω → γ) (g : Ω → β) (c : γ) (b : β) :
    law p (fun ω => (f ω, g ω)) (c, b) = law (restrict p g b) f c := by
  unfold law restrict
  rw [Finset.sum_filter, Finset.sum_filter]
  apply sum_congr rfl; intro ω _
  by_cases h1 : f ω = c <;> by_cases h2 : g ω = b <;> simp [h1, h2]

lemma law_comp (p : Ω → ℝ) (F : Ω → γ) (φ : γ → δ) (d : δ) :
    ∑ c ∈ univ.filter (fun c => φ c = d), law p F c = law p (fun ω => φ (F ω)) d := by
  unfold law
  rw [← Finset.sum_fiberwise_of_maps_to (s := univ.filter (fun ω => φ (F ω) = d))
    (t := univ.filter (fun c => φ c = d)) (g := F) (by intro x hx; simpa using hx) p]
  apply sum_congr rfl; intro c hc
  apply sum_congr _ (fun _ _ => rfl)
  ext ω
  simp only [mem_filter, mem_univ, true_and] at hc ⊢
  constructor
  · intro h; exact ⟨by rw [h]; exact hc, h⟩
  · exact fun h => h.2

/-- one fibre of the chain rule -/
lemma chain_fiber (P : ℝ) (q : β → ℝ) (hq : ∀ b, 0 ≤ q b) (hs : ∑ b, q b = P) :
    ∑ b, negMulLog (q b) = negMulLog P + P * ∑ b, negMulLog (q b / P) := by
  rcases eq_or_ne P 0 with h | h
  · subst h
    have hz : ∀ b, q b = 0 := fun b => (Finset.sum_eq_zero_iff_of_nonneg (fun b _ => hq b)).1 hs b (mem_univ b)
    simp [hz]
  · have e : ∀ b, negMulLog (q b) = (q b / P) * negMulLog P + P * negMulLog (q b / P) := by
      intro b; rw [← negMulLog_mul]; congr 1; field_simp
    rw [Finset.sum_congr rfl (fun b _ => e b), Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
      ← Finset.sum_div, hs, div_self h, one_mul]

/-- CHAIN RULE: H(f, g) = H(f) + H(g | f). -/
theorem chain_rule {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω) (f : Ω → γ) (g : Ω → β) :
    ent p (fun ω => (f ω, g ω)) = ent p f + condEnt p g f := by
  unfold ent condEnt
  rw [Fintype.sum_prod_type]
  simp only [law_pair]
  rw [← Finset.sum_add_distrib]
  apply sum_congr rfl; intro c _
  exact chain_fiber _ _ (fun b => law_nonneg (restrict_nonneg hp g b) f c) (law_restrict_sum p g f c)

/-- perspective Jensen for negMulLog: ∑ P_i negMulLog(q_i/P_i) ≤ (∑ P) negMulLog(∑ q / ∑ P). -/
lemma persp_le {ι : Type*} (s : Finset ι) (P q : ι → ℝ) (hP : ∀ i ∈ s, 0 ≤ P i) (hq : ∀ i ∈ s, 0 ≤ q i)
    (hz : ∀ i ∈ s, P i = 0 → q i = 0) :
    ∑ i ∈ s, P i * negMulLog (q i / P i) ≤ (∑ i ∈ s, P i) * negMulLog ((∑ i ∈ s, q i) / ∑ i ∈ s, P i) := by
  rcases eq_or_lt_of_le (sum_nonneg hP : 0 ≤ ∑ i ∈ s, P i) with h | h
  · have h0 : ∀ i ∈ s, P i = 0 := (Finset.sum_eq_zero_iff_of_nonneg hP).1 h.symm
    rw [← h, zero_mul]
    apply le_of_eq
    apply Finset.sum_eq_zero; intro i hi; rw [h0 i hi, zero_mul]
  · set S := ∑ i ∈ s, P i with hSdef
    have hS : S ≠ 0 := h.ne'
    have hw : ∀ i ∈ s, 0 ≤ P i / S := fun i hi => div_nonneg (hP i hi) h.le
    have hw1 : ∑ i ∈ s, P i / S = 1 := by rw [← Finset.sum_div, div_self hS]
    have hx : ∀ i ∈ s, q i / P i ∈ Set.Ici (0 : ℝ) := fun i hi => div_nonneg (hq i hi) (hP i hi)
    have hJ := concaveOn_negMulLog.le_map_sum hw hw1 hx
    simp only [smul_eq_mul] at hJ
    have e1 : ∑ i ∈ s, P i / S * (q i / P i) = (∑ i ∈ s, q i) / S := by
      rw [Finset.sum_div]; apply sum_congr rfl; intro i hi
      rcases eq_or_ne (P i) 0 with h0 | h0
      · simp [h0, hz i hi h0]
      · field_simp
    have e2 : ∑ i ∈ s, P i / S * negMulLog (q i / P i) = (∑ i ∈ s, P i * negMulLog (q i / P i)) / S := by
      rw [Finset.sum_div]; apply sum_congr rfl; intro i _; ring
    rw [e1, e2, div_le_iff₀ h] at hJ
    linarith

/-- conditioning on a coarser variable can only raise conditional entropy: H(g | f) ≤ H(g | φ ∘ f). -/
theorem condEnt_comp_le {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω) (g : Ω → β) (f : Ω → γ) (φ : γ → δ) :
    condEnt p g f ≤ condEnt p g (fun ω => φ (f ω)) := by
  unfold condEnt
  simp only [Finset.mul_sum]
  conv_lhs => rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  apply sum_le_sum; intro b _
  rw [← Finset.sum_fiberwise univ φ (fun c => law p f c * negMulLog (law (restrict p g b) f c / law p f c))]
  apply sum_le_sum; intro d _
  rw [← law_comp p f φ d, ← law_comp (restrict p g b) f φ d]
  apply persp_le
  · intro c _; exact law_nonneg hp f c
  · intro c _; exact law_nonneg (restrict_nonneg hp g b) f c
  · intro c _ h0
    exact le_antisymm ((law_restrict_le hp g f c b).trans h0.le) (law_nonneg (restrict_nonneg hp g b) f c)

lemma condEnt_unit {p : Ω → ℝ} (hp1 : ∑ ω, p ω = 1) (g : Ω → β) :
    condEnt p g (fun _ => ()) = ent p g := by
  have h1 : law p (fun _ : Ω => ()) () = 1 := by unfold law; simpa using hp1
  have h2 : ∀ b, law (restrict p g b) (fun _ : Ω => ()) () = law p g b := by
    intro b; unfold law restrict; simp [Finset.sum_filter]
  simp [condEnt, ent, h1, h2]

/-- conditioning reduces entropy: H(g | f) ≤ H(g). -/
theorem condEnt_le_ent {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1) (g : Ω → β) (f : Ω → γ) :
    condEnt p g f ≤ ent p g :=
  (condEnt_comp_le hp g f (fun _ => ())).trans_eq (condEnt_unit hp1 g)

/-- more conditioning reduces entropy: H(g | f, k) ≤ H(g | f). -/
theorem condEnt_pair_le {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω) (g : Ω → β) (f : Ω → γ) (k : Ω → δ) :
    condEnt p g (fun ω => (f ω, k ω)) ≤ condEnt p g f :=
  condEnt_comp_le hp g (fun ω => (f ω, k ω)) Prod.fst

/-- subadditivity: H(f, g) ≤ H(f) + H(g). -/
theorem ent_pair_le {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1) (f : Ω → γ) (g : Ω → β) :
    ent p (fun ω => (f ω, g ω)) ≤ ent p f + ent p g := by
  rw [chain_rule hp f g]; linarith [condEnt_le_ent hp hp1 g f]

theorem ent_nonneg {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1) (g : Ω → β) : 0 ≤ ent p g := by
  unfold ent; apply sum_nonneg; intro b _
  apply negMulLog_nonneg (law_nonneg hp g b)
  calc law p g b ≤ ∑ b', law p g b' :=
        single_le_sum (f := fun b' => law p g b') (fun b' _ => law_nonneg hp g b') (mem_univ b)
    _ = 1 := by rw [law_sum, hp1]

theorem condEnt_nonneg {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω) (g : Ω → β) (f : Ω → γ) : 0 ≤ condEnt p g f := by
  unfold condEnt
  apply sum_nonneg; intro c _
  apply mul_nonneg (law_nonneg hp f c)
  apply sum_nonneg; intro b _
  apply negMulLog_nonneg (div_nonneg (law_nonneg (restrict_nonneg hp g b) f c) (law_nonneg hp f c))
  rcases eq_or_lt_of_le (law_nonneg hp f c) with h | h
  · rw [← h, div_zero]; exact zero_le_one
  · exact (div_le_one h).2 (law_restrict_le hp g f c b)

lemma nml_sum_le_log {s : Finset β} (hs : s.Nonempty) (x : β → ℝ) (hx : ∀ b ∈ s, 0 ≤ x b)
    (h1 : ∑ b ∈ s, x b = 1) : ∑ b ∈ s, negMulLog (x b) ≤ log s.card := by
  have hn : (0 : ℝ) < s.card := by exact_mod_cast hs.card_pos
  have hn' : (s.card : ℝ) ≠ 0 := hn.ne'
  have hw1 : ∑ _b ∈ s, 1 / (s.card : ℝ) = 1 := by rw [Finset.sum_const, nsmul_eq_mul]; field_simp
  have hJ := concaveOn_negMulLog.le_map_sum (fun _ _ => by positivity) hw1 (fun b hb => (hx b hb : x b ∈ Set.Ici 0))
  simp only [smul_eq_mul, ← Finset.mul_sum, h1, mul_one] at hJ
  have e : negMulLog (1 / (s.card : ℝ)) = log s.card / s.card := by
    simp only [negMulLog, one_div, Real.log_inv]; ring
  rw [e] at hJ
  calc ∑ b ∈ s, negMulLog (x b) = s.card * (1 / s.card * ∑ b ∈ s, negMulLog (x b)) := by field_simp
    _ ≤ s.card * (log s.card / s.card) := mul_le_mul_of_nonneg_left hJ hn.le
    _ = log s.card := by field_simp

/-- support bound: if g takes values in S then H(g) ≤ log |S|. -/
theorem ent_le_log_card {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1) (g : Ω → β) (S : Finset β)
    (hS : ∀ ω, g ω ∈ S) : ent p g ≤ log S.card := by
  have hz : ∀ b ∉ S, law p g b = 0 := by
    intro b hb; unfold law; apply Finset.sum_eq_zero; intro ω hω
    simp only [mem_filter, mem_univ, true_and] at hω
    exact absurd (by rw [← hω]; exact hS ω) hb
  have hsum : ∑ b ∈ S, law p g b = 1 := by
    rw [← hp1, ← law_sum p g]; exact Finset.sum_subset (subset_univ S) (fun b _ hb => hz b hb)
  have hne : S.Nonempty := by
    by_contra h; rw [not_nonempty_iff_eq_empty] at h; subst h; simp at hsum
  unfold ent
  rw [← Finset.sum_subset (subset_univ S) (fun b _ hb => by simp [hz b hb])]
  exact nml_sum_le_log hne _ (fun b _ => law_nonneg hp g b) hsum

/-- binary form: for Bool-valued g, H(g | f) = ∑_c P(f = c) h(P(g = true | f = c)). -/
theorem condEnt_bool {p : Ω → ℝ} (g : Ω → Bool) (f : Ω → γ) :
    condEnt p g f = ∑ c, law p f c * binEntropy (law (restrict p g true) f c / law p f c) := by
  unfold condEnt
  apply sum_congr rfl; intro c _
  rcases eq_or_ne (law p f c) 0 with h | h
  · simp [h]
  · congr 1
    rw [Fintype.sum_bool, binEntropy_eq_negMulLog_add_negMulLog_one_sub]
    congr 2
    have hs := law_restrict_sum p g f c
    rw [Fintype.sum_bool] at hs
    field_simp
    linarith

end

end UCEntropy

#print axioms UCEntropy.chain_rule
#print axioms UCEntropy.condEnt_comp_le
#print axioms UCEntropy.condEnt_le_ent
#print axioms UCEntropy.condEnt_pair_le
#print axioms UCEntropy.ent_pair_le
#print axioms UCEntropy.ent_nonneg
#print axioms UCEntropy.condEnt_nonneg
#print axioms UCEntropy.ent_le_log_card
#print axioms UCEntropy.condEnt_bool
