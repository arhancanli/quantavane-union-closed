import UCProto2

/-! UCCouple (D2 step 24, 12 Dec 2026; hand-written): the SIGN COUPLING of Lemma 5.1 (manuscript 4.2) and the second
budget inequality ∑_k V_k ≤ log |S|.
Sample space: vectors x : Fin n → Bool × Bool × Bool (bit of copy 1, bit of copy 2, sign). The weight is built
coordinate by coordinate (`Wt`): given the prefix c, the next triple (b1, b2, s) has probability
  (1/2) · B(r_s(Q_k(c¹)), b1) · B(r_s(Q_k(c²)), b2),   r_s(x) = x ± δ x (1 - x),  B(r, b) = r if b else 1 - r,
where c¹, c² are the two copy prefixes and Q_k is the conditional probability of the law p (UCProto.Q).
Proved here, for every law p supported in a product-closed family S and every |δ| ≤ 1:
  * `Wt_sum`, `Wt_nonneg`: a probability weight; `marg`, `marg_next`: the prefix marginals are the recursive weights;
  * `copy_law`: EACH COPY HAS THE LAW OF A (every prefix length);
  * `stepC_and`: averaging the sign, the product bit is 1 with probability I(Q¹, Q²) = Q¹Q²(1 + δ²(1-Q¹)(1-Q²));
  * `sumV_le_log_card`: ∑_k V_k ≤ log |S| with V_k = E h(I(Q_k(A¹_<k), Q_k(A²_<k))) under the coupling;
  * `lemma51_ii`: uniform law on a union-closed family: ∑ V_k ≤ H; `budget41`: (4.1) third part
    ∑ g_k + 2 ∑ (s_k - m) e_k ≤ 0 with g_k = U_k + q V_k - 2 s_k e_k, any q ≥ 0, 1 + q = 2m, any s_k.
  * `Wc_ciid`: the CIID structure: Wc_k(c) = 2^{-k} Ws_k(c¹, σ) Ws_k(c², σ) (latent = the earlier signs). -/

open Real Finset

namespace UCCouple
open UCEntropy UCProto

section generic
variable {β : Type*} [Fintype β] [DecidableEq β] [Inhabited β]

def preG (n k : ℕ) (x : Fin n → β) : Fin k → β := fun j => if h : (j : ℕ) < n then x ⟨j, h⟩ else default
def coG (n k : ℕ) (x : Fin n → β) : β := if h : k < n then x ⟨k, h⟩ else default

noncomputable def Wt (step : (k : ℕ) → (Fin k → β) → β → ℝ) : (k : ℕ) → (Fin k → β) → ℝ
  | 0, _ => 1
  | k + 1, c => Wt step k (Fin.init c) * step k (Fin.init c) (c (Fin.last k))

lemma Wt_snoc (step : (k : ℕ) → (Fin k → β) → β → ℝ) (k : ℕ) (c : Fin k → β) (b : β) :
    Wt step (k + 1) (Fin.snoc (α := fun _ => β) c b) = Wt step k c * step k c b := by
  simp only [Wt, Fin.init_snoc, Fin.snoc_last]

lemma snoc_eq_iff {α : Type*} {k : ℕ} (c c' : Fin k → α) (b b' : α) :
    Fin.snoc (α := fun _ => α) c b = Fin.snoc (α := fun _ => α) c' b' ↔ c = c' ∧ b = b' := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · have := congrArg (fun f : Fin (k + 1) → α => Fin.init f) h
      simpa [Fin.init_snoc] using this
    · have := congrFun h (Fin.last k)
      simpa using this
  · rintro ⟨rfl, rfl⟩; rfl

lemma sum_snoc (n : ℕ) (f : (Fin (n + 1) → β) → ℝ) :
    ∑ x, f x = ∑ y : Fin n → β, ∑ b : β, f (Fin.snoc (α := fun _ => β) y b) := by
  let e : (Fin n → β) × β ≃ (Fin (n + 1) → β) :=
    { toFun := fun yb => Fin.snoc (α := fun _ => β) yb.1 yb.2
      invFun := fun x => (Fin.init x, x (Fin.last n))
      left_inv := fun yb => by simp [Fin.init_snoc, Fin.snoc_last]
      right_inv := fun x => by simp [Fin.snoc_init_self] }
  have := Fintype.sum_equiv e (fun yb : (Fin n → β) × β => f (Fin.snoc (α := fun _ => β) yb.1 yb.2)) f
    (fun _ => rfl)
  rw [← this, Fintype.sum_prod_type]

lemma preG_self (n : ℕ) (x : Fin n → β) : preG n n x = x := by
  funext j; simp [preG, j.2]

lemma preG_snoc_le {n k : ℕ} (hk : k ≤ n) (y : Fin n → β) (b : β) :
    preG (n + 1) k (Fin.snoc (α := fun _ => β) y b) = preG n k y := by
  funext j
  have h1 : (j : ℕ) < n := lt_of_lt_of_le j.2 hk
  have h2 : (j : ℕ) < n + 1 := by omega
  simp only [preG, dif_pos h1, dif_pos h2]
  simp [Fin.snoc, h1]

lemma preG_succ (n k : ℕ) (x : Fin n → β) :
    preG n (k + 1) x = Fin.snoc (α := fun _ => β) (preG n k x) (coG n k x) := by
  funext j
  refine Fin.lastCases ?_ (fun i => ?_) j
  · simp [preG, coG]
  · simp [preG]

lemma Wt_nonneg (step : (k : ℕ) → (Fin k → β) → β → ℝ) (hs0 : ∀ k c b, 0 ≤ step k c b) :
    ∀ k c, 0 ≤ Wt step k c
  | 0, _ => by simp [Wt]
  | k + 1, c => by simp only [Wt]; exact mul_nonneg (Wt_nonneg step hs0 k _) (hs0 _ _ _)

/-- the prefix marginal of the recursive weight is the recursive weight of the prefix -/
theorem marg (step : (k : ℕ) → (Fin k → β) → β → ℝ) (hs : ∀ k c, ∑ b, step k c b = 1) (k : ℕ) (c : Fin k → β) :
    ∀ n, k ≤ n → ∑ x : Fin n → β, (if preG n k x = c then Wt step n x else 0) = Wt step k c := by
  intro n hkn
  induction n, hkn using Nat.le_induction with
  | base =>
    simp only [preG_self]
    exact Fintype.sum_ite_eq' c (Wt step k)
  | succ n hkn ih =>
    rw [sum_snoc, ← ih]
    apply sum_congr rfl; intro y _
    simp only [preG_snoc_le hkn, Wt_snoc]
    by_cases h : preG n k y = c
    · simp only [h, if_true]; rw [← mul_sum, hs, mul_one]
    · simp [h]

lemma Wt_sum (step : (k : ℕ) → (Fin k → β) → β → ℝ) (hs : ∀ k c, ∑ b, step k c b = 1) (n : ℕ) :
    ∑ x : Fin n → β, Wt step n x = 1 := by
  have h := marg step hs 0 (fun j => j.elim0) n (Nat.zero_le n)
  have e : ∀ x : Fin n → β, (if preG n 0 x = (fun j : Fin 0 => j.elim0) then Wt step n x else 0) = Wt step n x :=
    fun x => if_pos (Subsingleton.elim _ _)
  simp only [e] at h
  rw [h]; rfl

theorem marg_next (step : (k : ℕ) → (Fin k → β) → β → ℝ) (hs : ∀ k c, ∑ b, step k c b = 1) {n k : ℕ} (hk : k < n)
    (c : Fin k → β) (b : β) :
    ∑ x : Fin n → β, (if preG n k x = c then (if coG n k x = b then Wt step n x else 0) else 0)
      = Wt step k c * step k c b := by
  rw [← Wt_snoc, ← marg step hs (k + 1) (Fin.snoc (α := fun _ => β) c b) n hk]
  apply sum_congr rfl; intro x _
  have hiff : (preG n (k + 1) x = Fin.snoc (α := fun _ => β) c b) ↔ (preG n k x = c ∧ coG n k x = b) := by
    rw [preG_succ, snoc_eq_iff]
  by_cases h1 : preG n k x = c <;> by_cases h2 : coG n k x = b
  · rw [if_pos (hiff.2 ⟨h1, h2⟩), if_pos h1, if_pos h2]
  · rw [if_neg (fun h => h2 (hiff.1 h).2), if_pos h1, if_neg h2]
  · rw [if_neg (fun h => h1 (hiff.1 h).1), if_neg h1]
  · rw [if_neg (fun h => h1 (hiff.1 h).1), if_neg h1]

end generic

/-! The sign coupling. -/

abbrev B3 := Bool × Bool × Bool

def sel (j : Bool) (b : B3) : Bool := cond j b.1 b.2.1
def mj {k : ℕ} (j : Bool) (c : Fin k → B3) : Fin k → Bool := fun i => sel j (c i)
def sg {k : ℕ} (c : Fin k → B3) : Fin k → Bool := fun i => (c i).2.2

noncomputable def Bk (r : ℝ) (b : Bool) : ℝ := cond b r (1 - r)
noncomputable def rr (δ : ℝ) (s : Bool) (x : ℝ) : ℝ := x + cond s δ (-δ) * (x * (1 - x))
/-- the paper's I(x, y) = x y [1 + τ (1-x)(1-y)] -/
noncomputable def Iτ (τ x y : ℝ) : ℝ := x * y * (1 + τ * (1 - x) * (1 - y))

noncomputable def stepC (n : ℕ) (p : (Fin n → Bool) → ℝ) (δ : ℝ) (k : ℕ) (c : Fin k → B3) (b : B3) : ℝ :=
  (1 / 2) * Bk (rr δ b.2.2 (Q n p k (mj true c))) b.1 * Bk (rr δ b.2.2 (Q n p k (mj false c))) b.2.1

noncomputable def Wc (n : ℕ) (p : (Fin n → Bool) → ℝ) (δ : ℝ) : (k : ℕ) → (Fin k → B3) → ℝ := Wt (stepC n p δ)

lemma stepC_sum (n : ℕ) (p : (Fin n → Bool) → ℝ) (δ : ℝ) (k : ℕ) (c : Fin k → B3) :
    ∑ b, stepC n p δ k c b = 1 := by
  simp [stepC, Fintype.sum_prod_type, Bk]; ring

/-- averaging the sign, the product bit is 1 with probability I(Q¹, Q²) with τ = δ² -/
lemma stepC_and (n : ℕ) (p : (Fin n → Bool) → ℝ) (δ : ℝ) (k : ℕ) (c : Fin k → B3) :
    ∑ b : B3, (if (b.1 && b.2.1) = true then stepC n p δ k c b else 0)
      = Iτ (δ ^ 2) (Q n p k (mj true c)) (Q n p k (mj false c)) := by
  simp [stepC, Fintype.sum_prod_type, Bk, rr, Iτ]; ring

/-- each copy's next bit has the conditional law Q (the sign averages out) -/
lemma stepC_copy (n : ℕ) (p : (Fin n → Bool) → ℝ) (δ : ℝ) (k : ℕ) (c : Fin k → B3) (j a : Bool) :
    ∑ b : B3, (if sel j b = a then stepC n p δ k c b else 0) = Bk (Q n p k (mj j c)) a := by
  cases j <;> cases a <;> simp [stepC, sel, Fintype.sum_prod_type, Bk, rr] <;> ring

lemma Q_mem (n : ℕ) (p : (Fin n → Bool) → ℝ) (hp : ∀ ω, 0 ≤ p ω) (k : ℕ) (a : Fin k → Bool) :
    0 ≤ Q n p k a ∧ Q n p k a ≤ 1 := by
  unfold Q
  have h0 := law_nonneg (restrict_nonneg hp (co n k) true) (pre n k) a
  have h1 := law_restrict_le hp (co n k) (pre n k) a true
  exact ⟨div_nonneg h0 (le_trans h0 h1), div_le_one_of_le₀ h1 (le_trans h0 h1)⟩

lemma rr_mem {δ x : ℝ} (hδ0 : -1 ≤ δ) (hδ1 : δ ≤ 1) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (s : Bool) :
    0 ≤ rr δ s x ∧ rr δ s x ≤ 1 := by
  have hq : 0 ≤ x * (1 - x) := mul_nonneg hx0 (by linarith)
  have ha := mul_nonneg hq (by linarith : (0:ℝ) ≤ 1 - δ)
  have hb := mul_nonneg hq (by linarith : (0:ℝ) ≤ 1 + δ)
  have hc := sq_nonneg (1 - x)
  have hd := sq_nonneg x
  cases s <;> simp only [rr, cond_true, cond_false] <;> constructor <;> nlinarith

lemma Bk_nonneg {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) (b : Bool) : 0 ≤ Bk r b := by
  cases b <;> simp only [Bk, cond_true, cond_false] <;> linarith

lemma stepC_nonneg (n : ℕ) (p : (Fin n → Bool) → ℝ) (hp : ∀ ω, 0 ≤ p ω) {δ : ℝ} (hδ0 : -1 ≤ δ) (hδ1 : δ ≤ 1)
    (k : ℕ) (c : Fin k → B3) (b : B3) : 0 ≤ stepC n p δ k c b := by
  obtain ⟨q1, q1'⟩ := Q_mem n p hp k (mj true c)
  obtain ⟨q2, q2'⟩ := Q_mem n p hp k (mj false c)
  obtain ⟨r1, r1'⟩ := rr_mem hδ0 hδ1 q1 q1' b.2.2
  obtain ⟨r2, r2'⟩ := rr_mem hδ0 hδ1 q2 q2' b.2.2
  unfold stepC
  exact mul_nonneg (mul_nonneg (by norm_num) (Bk_nonneg r1 r1' _)) (Bk_nonneg r2 r2' _)

lemma mj_snoc {k : ℕ} (j : Bool) (c : Fin k → B3) (b : B3) :
    mj j (Fin.snoc (α := fun _ => B3) c b) = Fin.snoc (α := fun _ => Bool) (mj j c) (sel j b) := by
  funext i
  refine Fin.lastCases ?_ (fun i => ?_) i
  · simp [mj]
  · simp [mj]

/-- the prefix laws of A factor through Q (chain rule for probabilities, 0/0 = 0 handled) -/
lemma law_pre_succ (n : ℕ) (p : (Fin n → Bool) → ℝ) (hp : ∀ ω, 0 ≤ p ω) {k : ℕ} (a0 : Fin k → Bool) (aL : Bool) :
    law p (pre n (k + 1)) (Fin.snoc (α := fun _ => Bool) a0 aL) = law p (pre n k) a0 * Bk (Q n p k a0) aL := by
  have e1 : law p (pre n (k + 1)) (Fin.snoc (α := fun _ => Bool) a0 aL)
      = law p (fun ω => (pre n k ω, co n k ω)) (a0, aL) := by
    unfold law
    apply sum_congr _ (fun _ _ => rfl)
    ext ω
    simp only [mem_filter, mem_univ, true_and, pre_snoc, snoc_eq_iff, Prod.mk.injEq]
  rw [e1, law_pair]
  have hsum := law_restrict_sum p (co n k) (pre n k) a0
  rw [Fintype.sum_bool] at hsum
  have hT0 := law_nonneg (restrict_nonneg hp (co n k) true) (pre n k) a0
  have hF0 := law_nonneg (restrict_nonneg hp (co n k) false) (pre n k) a0
  unfold Q
  set P := law p (pre n k) a0
  set R := law (restrict p (co n k) true) (pre n k) a0
  set Rf := law (restrict p (co n k) false) (pre n k) a0
  rcases eq_or_ne P 0 with hP | hP
  · have hR : R = 0 := by linarith
    have hRf : Rf = 0 := by linarith
    cases aL
    · show Rf = P * Bk (R / P) false; simp [Bk, hP, hRf]
    · show R = P * Bk (R / P) true; simp [Bk, hP, hR]
  · cases aL
    · show Rf = P * Bk (R / P) false; simp only [Bk, cond_false]; field_simp; linarith
    · show R = P * Bk (R / P) true; simp only [Bk, cond_true]; field_simp

lemma pre_self (n : ℕ) (ω : Fin n → Bool) : pre n n ω = ω := by
  funext j; simp [pre, j.2]

/-- EACH COPY HAS THE LAW OF A: the copy-j prefix of length k ≤ n has the law of A_{<k}. -/
theorem copy_law (n : ℕ) (p : (Fin n → Bool) → ℝ) (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1) (δ : ℝ) (j : Bool) :
    ∀ k, k ≤ n → ∀ a : Fin k → Bool,
      ∑ c : Fin k → B3, (if mj j c = a then Wc n p δ k c else 0) = law p (pre n k) a := by
  intro k
  induction k with
  | zero =>
    intro _ a
    have e1 : ∀ c : Fin 0 → B3, mj j c = a := fun _ => Subsingleton.elim _ _
    have e2 : ∀ ω : Fin n → Bool, pre n 0 ω = a := fun _ => Subsingleton.elim _ _
    unfold law
    simp [e1, e2, hp1, Wc, Wt]
  | succ k ih =>
    intro hk a
    rw [← Fin.snoc_init_self a]
    set a0 := Fin.init a
    set aL := a (Fin.last k)
    rw [sum_snoc, law_pre_succ n p hp a0 aL, ← ih (Nat.le_of_succ_le hk) a0, sum_mul]
    apply sum_congr rfl; intro c _
    simp only [Wc, Wt_snoc, mj_snoc, snoc_eq_iff]
    by_cases h : mj j c = a0
    · have e := stepC_copy n p δ k c j aL
      rw [h] at e
      simp only [h, true_and, if_true]
      rw [← e, mul_sum]
      apply sum_congr rfl; intro b _
      split_ifs <;> simp
    · simp [h]

lemma law_self (n : ℕ) (p : (Fin n → Bool) → ℝ) (a : Fin n → Bool) : law p (pre n n) a = p a := by
  unfold law
  simp only [pre_self]
  rw [Finset.filter_eq' univ a]; simp

/-- support: a point of positive coupling weight has both copies in the support of p -/
lemma copy_supp (n : ℕ) (p : (Fin n → Bool) → ℝ) (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1) {δ : ℝ}
    (hδ0 : -1 ≤ δ) (hδ1 : δ ≤ 1) (j : Bool) (x : Fin n → B3) (hx : Wc n p δ n x ≠ 0) : p (mj j x) ≠ 0 := by
  have hW0 := Wt_nonneg (stepC n p δ) (stepC_nonneg n p hp hδ0 hδ1)
  have hcl := copy_law n p hp hp1 δ j n le_rfl (mj j x)
  rw [law_self] at hcl
  have hle : (if mj j x = mj j x then Wc n p δ n x else 0)
      ≤ ∑ c : Fin n → B3, (if mj j c = mj j x then Wc n p δ n c else 0) :=
    Finset.single_le_sum (f := fun c => if mj j c = mj j x then Wc n p δ n c else 0)
      (fun c _ => by split_ifs; exact hW0 n c; exact le_rfl) (mem_univ x)
  rw [if_pos rfl, hcl] at hle
  have hpos : 0 < Wc n p δ n x := lt_of_le_of_ne (hW0 n x) (Ne.symm hx)
  exact ne_of_gt (lt_of_lt_of_le hpos hle)

/-- V_k under the sign coupling: E h(I(Q_k(A¹_<k), Q_k(A²_<k))), τ = δ² -/
noncomputable def V (n : ℕ) (p : (Fin n → Bool) → ℝ) (δ : ℝ) (k : ℕ) : ℝ :=
  ∑ c : Fin k → B3, Wc n p δ k c * binEntropy (Iτ (δ ^ 2) (Q n p k (mj true c)) (Q n p k (mj false c)))

/-- LEMMA 5.1, SECOND INEQUALITY, for every law supported in a product-closed family: ∑_k V_k ≤ log |S|. -/
theorem sumV_le_log_card (n : ℕ) (p : (Fin n → Bool) → ℝ) (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1)
    (S : Finset (Fin n → Bool)) (hS : ∀ ω, p ω ≠ 0 → ω ∈ S)
    (hcl : ∀ a ∈ S, ∀ b ∈ S, (fun i => a i && b i) ∈ S) {δ : ℝ} (hδ0 : -1 ≤ δ) (hδ1 : δ ≤ 1) :
    ∑ k ∈ range n, V n p δ k ≤ log S.card := by
  set W : (Fin n → B3) → ℝ := Wc n p δ n with hWdef
  have hs := stepC_sum n p δ
  have hW : ∀ x, 0 ≤ W x := Wt_nonneg (stepC n p δ) (stepC_nonneg n p hp hδ0 hδ1) n
  have hW1 : ∑ x, W x = 1 := Wt_sum (stepC n p δ) hs n
  have hS' : ∀ x, W x ≠ 0 → (fun i => mj true x i && mj false x i) ∈ S := fun x hx =>
    hcl _ (hS _ (copy_supp n p hp hp1 hδ0 hδ1 true x hx)) _ (hS _ (copy_supp n p hp hp1 hδ0 hδ1 false x hx))
  have hF : ∀ k x, pre n k (fun i => mj true x i && mj false x i)
      = (fun c : Fin k → B3 => fun i => (c i).1 && (c i).2.1) (preG n k x) := by
    intro k x; funext j; simp only [pre, preG, mj, sel]; split_ifs <;> rfl
  have h := sumCond_le_log_card n W hW hW1 (fun x => mj true x) (fun x => mj false x) S hS'
    (fun k => Fin k → B3) (fun k => preG n k) (fun k c => fun i => (c i).1 && (c i).2.1) hF
  refine le_trans (le_of_eq ?_) h
  apply sum_congr rfl; intro k hk
  have hk' : k < n := mem_range.mp hk
  have hlaw : ∀ f : Fin k → B3, law W (preG n k) f = Wc n p δ k f := by
    intro f; unfold law; rw [sum_filter]; exact marg (stepC n p δ) hs k f n hk'.le
  have hco : ∀ x : Fin n → B3, co n k (fun i => mj true x i && mj false x i)
      = ((coG n k x).1 && (coG n k x).2.1) := by
    intro x; simp [co, coG, hk', mj, sel]
  have hres : ∀ f : Fin k → B3,
      law (restrict W (fun x => co n k (fun i => mj true x i && mj false x i)) true) (preG n k) f
        = Wc n p δ k f * Iτ (δ ^ 2) (Q n p k (mj true f)) (Q n p k (mj false f)) := by
    intro f
    unfold law UCEntropy.restrict
    rw [sum_filter]
    have key : ∀ x : Fin n → B3,
        (if preG n k x = f then (if co n k (fun i => mj true x i && mj false x i) = true then W x else 0) else 0)
          = ∑ b : B3, (if (b.1 && b.2.1) = true then
              (if preG n k x = f then (if coG n k x = b then W x else 0) else 0) else 0) := by
      intro x
      rw [hco x]
      by_cases h1 : preG n k x = f
      · simp only [h1, if_true]
        rw [Finset.sum_eq_single (coG n k x)]
        · simp
        · intro b _ hb
          have : coG n k x ≠ b := fun h => hb h.symm
          simp [this]
        · simp
      · simp [h1]
    rw [sum_congr rfl (fun x _ => key x), Finset.sum_comm, ← stepC_and n p δ k f, mul_sum]
    apply sum_congr rfl; intro b _
    by_cases hb : (b.1 && b.2.1) = true
    · simp only [hb, if_true]
      exact marg_next (stepC n p δ) hs hk' f b
    · simp [hb]
  rw [condEnt_eq_of_prob W _ (preG n k) (fun f => Iτ (δ ^ 2) (Q n p k (mj true f)) (Q n p k (mj false f)))]
  · unfold V
    apply sum_congr rfl; intro f _
    rw [hlaw]
  · intro f hf
    rw [hres f, ← hlaw f]
    field_simp

/-- LEMMA 5.1, second inequality, paper form: uniform law on a union-closed family (absence vectors): ∑ V_k ≤ H. -/
theorem lemma51_ii (n : ℕ) (S : Finset (Fin n → Bool)) (hS : S.Nonempty)
    (hcl : ∀ a ∈ S, ∀ b ∈ S, (fun i => a i && b i) ∈ S) {δ : ℝ} (hδ0 : -1 ≤ δ) (hδ1 : δ ≤ 1) :
    let p : (Fin n → Bool) → ℝ := fun ω => if ω ∈ S then 1 / (S.card : ℝ) else 0
    ∑ k ∈ range n, V n p δ k ≤ ent p (fun ω => ω) := by
  intro p
  have hN : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
  have hp : ∀ ω, 0 ≤ p ω := by intro ω; simp only [p]; split_ifs <;> positivity
  have hp1 : ∑ ω, p ω = 1 := by
    simp only [p]; rw [Finset.sum_ite_mem, Finset.univ_inter, sum_const, nsmul_eq_mul]; field_simp
  rw [ent_uniform_on n S hS]
  refine sumV_le_log_card n p hp hp1 S (fun ω hω => ?_) hcl hδ0 hδ1
  by_contra h; exact hω (by simp [p, h])

/-- (4.1), third part: ∑ g_k + 2 ∑ (s_k - m) e_k ≤ 0 with g_k = U_k + q V_k - 2 s_k e_k, for the uniform law on a
union-closed family, any q ≥ 0 and m with 1 + q = 2m, any reals s_k (the paper takes s_k = P(A_k = 1)). -/
theorem budget41 (n : ℕ) (S : Finset (Fin n → Bool)) (hS : S.Nonempty)
    (hcl : ∀ a ∈ S, ∀ b ∈ S, (fun i => a i && b i) ∈ S) {δ : ℝ} (hδ0 : -1 ≤ δ) (hδ1 : δ ≤ 1)
    (q m : ℝ) (hq : 0 ≤ q) (hm : 1 + q = 2 * m) (s : ℕ → ℝ) :
    let p : (Fin n → Bool) → ℝ := fun ω => if ω ∈ S then 1 / (S.card : ℝ) else 0
    ∑ k ∈ range n, (U n p k + q * V n p δ k - 2 * s k * condEnt p (co n k) (pre n k))
      + 2 * ∑ k ∈ range n, (s k - m) * condEnt p (co n k) (pre n k) ≤ 0 := by
  intro p
  obtain ⟨hU, hH⟩ := lemma51_i n S hS hcl
  have hV := lemma51_ii n S hS hcl hδ0 hδ1
  set H := ent p (fun ω => ω)
  have e : ∑ k ∈ range n, (U n p k + q * V n p δ k - 2 * s k * condEnt p (co n k) (pre n k))
      + 2 * ∑ k ∈ range n, (s k - m) * condEnt p (co n k) (pre n k)
      = ∑ k ∈ range n, U n p k + q * ∑ k ∈ range n, V n p δ k
        - 2 * m * ∑ k ∈ range n, condEnt p (co n k) (pre n k) := by
    rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib, ← sum_sub_distrib]
    apply sum_congr rfl; intro k _; ring
  rw [e, ← hH]
  have hU' : ∑ k ∈ range n, U n p k ≤ H := hU
  have hV' : ∑ k ∈ range n, V n p δ k ≤ H := hV
  have h3 : q * ∑ k ∈ range n, V n p δ k ≤ q * H := mul_le_mul_of_nonneg_left hV' hq
  have h4 : (1 + q - 2 * m) * H = 0 := by rw [show 1 + q - 2 * m = 0 by linarith]; ring
  linarith

/-- the CIID structure of the coupling: one signed copy, and the pair weight factors given the signs -/
noncomputable def Ws (n : ℕ) (p : (Fin n → Bool) → ℝ) (δ : ℝ) : (k : ℕ) → (Fin k → Bool × Bool) → ℝ :=
  Wt (fun k c b => Bk (rr δ b.2 (Q n p k (fun i => (c i).1))) b.1)

theorem Wc_ciid (n : ℕ) (p : (Fin n → Bool) → ℝ) (δ : ℝ) :
    ∀ (k : ℕ) (c : Fin k → B3), Wc n p δ k c
      = (1 / 2) ^ k * Ws n p δ k (fun i => ((c i).1, (c i).2.2)) * Ws n p δ k (fun i => ((c i).2.1, (c i).2.2))
  | 0, c => by simp [Wc, Ws, Wt]
  | k + 1, c => by
    rw [← Fin.snoc_init_self c]
    have hW : Wc n p δ (k + 1) (Fin.snoc (α := fun _ => B3) (Fin.init c) (c (Fin.last k)))
        = Wc n p δ k (Fin.init c) * stepC n p δ k (Fin.init c) (c (Fin.last k)) := Wt_snoc _ _ _ _
    rw [hW, Wc_ciid n p δ k (Fin.init c)]
    have h1 : (fun i => ((Fin.snoc (α := fun _ => B3) (Fin.init c) (c (Fin.last k)) i).1,
        (Fin.snoc (α := fun _ => B3) (Fin.init c) (c (Fin.last k)) i).2.2))
        = Fin.snoc (α := fun _ => Bool × Bool) (fun i => ((Fin.init c i).1, (Fin.init c i).2.2))
          ((c (Fin.last k)).1, (c (Fin.last k)).2.2) := by
      funext i; refine Fin.lastCases ?_ (fun i => ?_) i <;> simp
    have h2 : (fun i => ((Fin.snoc (α := fun _ => B3) (Fin.init c) (c (Fin.last k)) i).2.1,
        (Fin.snoc (α := fun _ => B3) (Fin.init c) (c (Fin.last k)) i).2.2))
        = Fin.snoc (α := fun _ => Bool × Bool) (fun i => ((Fin.init c i).2.1, (Fin.init c i).2.2))
          ((c (Fin.last k)).2.1, (c (Fin.last k)).2.2) := by
      funext i; refine Fin.lastCases ?_ (fun i => ?_) i <;> simp
    rw [h1, h2, Ws, Wt_snoc, Wt_snoc]
    simp only [stepC, pow_succ]
    rw [show mj true (Fin.init c) = fun i => (Fin.init c i).1 from rfl,
      show mj false (Fin.init c) = fun i => (Fin.init c i).2.1 from rfl]
    ring

end UCCouple

#print axioms UCCouple.marg
#print axioms UCCouple.copy_law
#print axioms UCCouple.stepC_and
#print axioms UCCouple.sumV_le_log_card
#print axioms UCCouple.lemma51_ii
#print axioms UCCouple.budget41
#print axioms UCCouple.Wc_ciid
