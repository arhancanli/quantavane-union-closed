import UCEntropy2

/-! UCProto (D2 step 23, 12 Dec 2026; hand-written): Lemma 5.1, first inequality (sum_i U_i <= H), on the product space.
Setting (paper v7, Section 5): a family is a Finset `S` of absence vectors `Fin n → Bool`, closed under coordinatewise
product (AND; = union of members). `p` is any probability weight on `Fin n → Bool` supported in `S` (uniform on `S` for
the paper, `ent_uniform_on` gives H = log |S|). For the order 0, 1, ..., n-1:
  pre n k ω  = the prefix A_{<k} (as `Fin k → Bool`),  co n k ω = the bit A_k,
  Q n p k a  = P(A_k = 1 | A_{<k} = a),
  U n p k    = E_{μ⊗μ} h(Q_k(A) Q_k(A'))   (two independent copies),
Theorem `sumU_le_log_card`: ∑_{k<n} U_k ≤ log |S|.  Proof (as in the paper): C = A ∧ A' lies in S, so H(C) ≤ log |S|;
n-step chain rule for C; conditioning on the pair of separate prefixes is finer than conditioning on the prefix of C;
given both prefixes, the bit C_k is 1 with probability Q_k(a) Q_k(b) (independence: the law on the product space
factorises), so the conditional entropy is U_k (binary form).  Also: H(A) = ∑_k e_k (`ent_chain_coords`), and for the
uniform law `lemma51_i`: ∑ U_k ≤ H(A) = log |F|. Standard axioms only. -/

open Real Finset

namespace UCEntropy

/-- product weights and product laws -/
lemma law_prod {α : Type*} [Fintype α] (p q : α → ℝ) {γ δ : Type*} [DecidableEq γ] [DecidableEq δ]
    (f : α → γ) (g : α → δ) (a : γ) (b : δ) :
    law (fun x : α × α => p x.1 * q x.2) (fun x => (f x.1, g x.2)) (a, b) = law p f a * law q g b := by
  unfold law
  rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_mul_sum]
  apply sum_congr rfl; intro x _; apply sum_congr rfl; intro y _
  by_cases ha : f x = a <;> by_cases hb : g y = b <;> simp [ha, hb]

lemma restrict_prod {α : Type*} [Fintype α] (p : α → ℝ) (g : α → Bool) :
    restrict (fun x : α × α => p x.1 * p x.2) (fun x => g x.1 && g x.2) true
      = fun x => restrict p g true x.1 * restrict p g true x.2 := by
  funext x; unfold restrict
  by_cases h1 : g x.1 = true <;> by_cases h2 : g x.2 = true <;> simp [h1, h2]

lemma prod_weight_sum {α : Type*} [Fintype α] (p : α → ℝ) (hp1 : ∑ ω, p ω = 1) :
    ∑ x : α × α, p x.1 * p x.2 = 1 := by
  rw [Fintype.sum_prod_type, ← Finset.sum_mul_sum, hp1, one_mul]

/-- support version of the support bound: only points of positive weight need to map into S -/
theorem ent_le_log_card' {Ω β : Type*} [Fintype Ω] [Fintype β] [DecidableEq β] {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω)
    (hp1 : ∑ ω, p ω = 1) (g : Ω → β) (S : Finset β) (hS : ∀ ω, p ω ≠ 0 → g ω ∈ S) : ent p g ≤ log S.card := by
  have hz : ∀ b ∉ S, law p g b = 0 := by
    intro b hb; unfold law; apply Finset.sum_eq_zero; intro ω hω
    simp only [mem_filter, mem_univ, true_and] at hω
    by_contra h; exact hb (hω ▸ hS ω h)
  have hsum : ∑ b ∈ S, law p g b = 1 := by
    rw [← hp1, ← law_sum p g]; exact Finset.sum_subset (subset_univ S) (fun b _ hb => hz b hb)
  have hne : S.Nonempty := by
    by_contra h; rw [not_nonempty_iff_eq_empty] at h; subst h; simp at hsum
  unfold ent
  rw [← Finset.sum_subset (subset_univ S) (fun b _ hb => by simp [hz b hb])]
  exact nml_sum_le_log hne _ (fun b _ => law_nonneg hp g b) hsum

end UCEntropy

namespace UCProto
open UCEntropy

/-- prefix A_{<k} and bit A_k of an absence vector (out-of-range positions read as false) -/
def pre (n k : ℕ) (ω : Fin n → Bool) : Fin k → Bool := fun j => if h : (j : ℕ) < n then ω ⟨j, h⟩ else false
def co (n k : ℕ) (ω : Fin n → Bool) : Bool := if h : k < n then ω ⟨k, h⟩ else false

lemma pre_snoc (n k : ℕ) (ω : Fin n → Bool) :
    pre n (k + 1) ω = Fin.snoc (α := fun _ => Bool) (pre n k ω) (co n k ω) := by
  funext j
  refine Fin.lastCases ?_ (fun i => ?_) j
  · simp [pre, co]
  · simp [pre]

lemma pre_init (n k : ℕ) (ω : Fin n → Bool) :
    (pre n k ω, co n k ω) = (Fin.init (pre n (k + 1) ω), pre n (k + 1) ω (Fin.last k)) := by
  refine Prod.ext ?_ ?_
  · funext j; simp [pre, Fin.init]
  · simp [pre, co]

lemma pre_zero (n : ℕ) (ω ω' : Fin n → Bool) : pre n 0 ω = pre n 0 ω' := Subsingleton.elim _ _

lemma pre_full (n : ℕ) (ω : Fin n → Bool) : ω = (fun a i => a ⟨i.1, i.2⟩) (pre n n ω) := by
  funext i; simp [pre, i.isLt]

lemma pre_and (n k : ℕ) (a b : Fin n → Bool) :
    pre n k (fun i => a i && b i) = fun j => pre n k a j && pre n k b j := by
  funext j; simp only [pre]; split_ifs <;> rfl

lemma co_and (n k : ℕ) (a b : Fin n → Bool) : co n k (fun i => a i && b i) = (co n k a && co n k b) := by
  simp only [co]; split_ifs <;> rfl

/-- Q_k(a) = P(A_k = 1 | A_{<k} = a) and U_k = E h(Q_k(A) Q_k(A')) over two independent copies -/
noncomputable def Q (n : ℕ) (p : (Fin n → Bool) → ℝ) (k : ℕ) (a : Fin k → Bool) : ℝ :=
  law (restrict p (co n k) true) (pre n k) a / law p (pre n k) a

noncomputable def U (n : ℕ) (p : (Fin n → Bool) → ℝ) (k : ℕ) : ℝ :=
  ∑ a, ∑ b, law p (pre n k) a * law p (pre n k) b * binEntropy (Q n p k a * Q n p k b)

/-- the chain rule along the coordinates: H(A) = ∑_k H(A_k | A_{<k}) -/
theorem ent_chain_coords (n : ℕ) {Ω : Type*} [Fintype Ω] {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1)
    (A : Ω → (Fin n → Bool)) :
    ent p A = ∑ k ∈ range n, condEnt p (fun ω => co n k (A ω)) (fun ω => pre n k (A ω)) := by
  have h1 : ent p A = ent p (fun ω => pre n n (A ω)) :=
    ent_congr hp A (fun ω => pre n n (A ω)) (pre n n) (fun a i => a ⟨i.1, i.2⟩) (fun _ => rfl)
      (fun ω => pre_full n (A ω))
  rw [h1]
  exact chain_telescope hp hp1 (fun k => Fin k → Bool) (fun k ω => pre n k (A ω)) (fun k ω => co n k (A ω))
    (fun k x => Fin.snoc (α := fun _ => Bool) x.1 x.2) (fun k y => (Fin.init y, y (Fin.last k)))
    (fun k ω => pre_snoc n k (A ω)) (fun k ω => pre_init n k (A ω)) (fun ω ω' => pre_zero n _ _) n

/-- the k-th conditional entropy of the product bit given the two separate prefixes is U_k -/
theorem condEnt_pair_eq_U (n : ℕ) (p : (Fin n → Bool) → ℝ) (k : ℕ) :
    condEnt (fun x : (Fin n → Bool) × (Fin n → Bool) => p x.1 * p x.2)
      (fun x => co n k x.1 && co n k x.2) (fun x => (pre n k x.1, pre n k x.2)) = U n p k := by
  rw [condEnt_bool, restrict_prod, Fintype.sum_prod_type]
  unfold U
  apply sum_congr rfl; intro a _; apply sum_congr rfl; intro b _
  rw [law_prod, law_prod]
  unfold Q
  rw [mul_div_mul_comm]

/-- LEMMA 5.1, first inequality, for any law supported in a product-closed family S: ∑_k U_k ≤ log |S|. -/
theorem sumU_le_log_card (n : ℕ) (p : (Fin n → Bool) → ℝ) (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1)
    (S : Finset (Fin n → Bool)) (hS : ∀ ω, p ω ≠ 0 → ω ∈ S)
    (hcl : ∀ a ∈ S, ∀ b ∈ S, (fun i => a i && b i) ∈ S) :
    ∑ k ∈ range n, U n p k ≤ log S.card := by
  set pp : (Fin n → Bool) × (Fin n → Bool) → ℝ := fun x => p x.1 * p x.2 with hppdef
  have hpp : ∀ x, 0 ≤ pp x := fun x => mul_nonneg (hp x.1) (hp x.2)
  have hpp1 : ∑ x, pp x = 1 := prod_weight_sum p hp1
  set C : (Fin n → Bool) × (Fin n → Bool) → (Fin n → Bool) := fun x i => x.1 i && x.2 i with hCdef
  -- H(C) ≤ log |S|: C lands in S wherever the product weight is positive
  have hHC : ent pp C ≤ log S.card := by
    apply ent_le_log_card' hpp hpp1 C S
    intro x hx
    have h1 : p x.1 ≠ 0 := fun h => hx (by simp [hppdef, h])
    have h2 : p x.2 ≠ 0 := fun h => hx (by simp [hppdef, h])
    exact hcl _ (hS _ h1) _ (hS _ h2)
  -- chain rule for C
  have hchain := ent_chain_coords n hpp hpp1 C
  -- each step: separate prefixes are finer than the prefix of C
  have hstep : ∀ k, U n p k ≤ condEnt pp (fun x => co n k (C x)) (fun x => pre n k (C x)) := by
    intro k
    have hg : (fun x => co n k (C x)) = (fun x : (Fin n → Bool) × (Fin n → Bool) => co n k x.1 && co n k x.2) := by
      funext x; exact co_and n k x.1 x.2
    have hf : (fun x => pre n k (C x)) =
        (fun x : (Fin n → Bool) × (Fin n → Bool) =>
          (fun ab : (Fin k → Bool) × (Fin k → Bool) => fun j => ab.1 j && ab.2 j) (pre n k x.1, pre n k x.2)) := by
      funext x; exact pre_and n k x.1 x.2
    rw [hg, hf, ← condEnt_pair_eq_U n p k]
    exact condEnt_comp_le hpp (fun x : (Fin n → Bool) × (Fin n → Bool) => co n k x.1 && co n k x.2)
      (fun x : (Fin n → Bool) × (Fin n → Bool) => (pre n k x.1, pre n k x.2))
      (fun ab : (Fin k → Bool) × (Fin k → Bool) => fun j => ab.1 j && ab.2 j)
  calc ∑ k ∈ range n, U n p k ≤ ∑ k ∈ range n, condEnt pp (fun x => co n k (C x)) (fun x => pre n k (C x)) :=
        Finset.sum_le_sum (fun k _ => hstep k)
    _ = ent pp C := hchain.symm
    _ ≤ log S.card := hHC

/-- the uniform law on a nonempty family has entropy log |S| -/
theorem ent_uniform_on (n : ℕ) (S : Finset (Fin n → Bool)) (hS : S.Nonempty) :
    ent (fun ω => if ω ∈ S then 1 / (S.card : ℝ) else 0) (fun ω => ω) = log S.card := by
  have hN : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
  have hl : ∀ c, law (fun ω => if ω ∈ S then 1 / (S.card : ℝ) else 0) (fun ω => ω) c
      = if c ∈ S then 1 / (S.card : ℝ) else 0 := by
    intro c; unfold law; rw [Finset.filter_eq']; simp only [mem_univ, if_true, sum_singleton]
  unfold ent; simp only [hl]
  have h2 : ∀ c : Fin n → Bool, negMulLog (if c ∈ S then 1 / (S.card : ℝ) else 0)
      = if c ∈ S then negMulLog (1 / (S.card : ℝ)) else 0 := by
    intro c; split_ifs <;> simp
  simp only [h2]
  rw [Finset.sum_ite_mem, Finset.univ_inter, sum_const, nsmul_eq_mul, negMulLog_def]
  simp only [one_div, Real.log_inv]
  rw [show (S.card : ℝ) * (-(S.card : ℝ)⁻¹ * -log (S.card)) = ((S.card : ℝ) * (S.card : ℝ)⁻¹) * log (S.card) by ring,
    mul_inv_cancel₀ hN.ne', one_mul]

/-- LEMMA 5.1 (first inequality), paper form: uniform law on a product-closed family F (absence vectors, i.e. a
union-closed family), any n: ∑_i U_i ≤ H(A) = log |F|; and H(A) = ∑_i e_i with e_i = H(A_i | A_{<i}). -/
theorem lemma51_i (n : ℕ) (S : Finset (Fin n → Bool)) (hS : S.Nonempty)
    (hcl : ∀ a ∈ S, ∀ b ∈ S, (fun i => a i && b i) ∈ S) :
    let p : (Fin n → Bool) → ℝ := fun ω => if ω ∈ S then 1 / (S.card : ℝ) else 0
    ∑ k ∈ range n, U n p k ≤ ent p (fun ω => ω) ∧
      ent p (fun ω => ω) = ∑ k ∈ range n, condEnt p (co n k) (pre n k) := by
  intro p
  have hN : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
  have hp : ∀ ω, 0 ≤ p ω := by intro ω; simp only [p]; split_ifs <;> positivity
  have hp1 : ∑ ω, p ω = 1 := by
    simp only [p]; rw [Finset.sum_ite_mem, Finset.univ_inter, sum_const, nsmul_eq_mul]; field_simp
  refine ⟨?_, ent_chain_coords n hp hp1 (fun ω => ω)⟩
  rw [ent_uniform_on n S hS]
  refine sumU_le_log_card n p hp hp1 S (fun ω hω => ?_) hcl
  by_contra h; exact hω (by simp [p, h])

end UCProto

#print axioms UCEntropy.law_prod
#print axioms UCEntropy.ent_le_log_card'
#print axioms UCProto.ent_chain_coords
#print axioms UCProto.condEnt_pair_eq_U
#print axioms UCProto.sumU_le_log_card
#print axioms UCProto.ent_uniform_on
#print axioms UCProto.lemma51_i
