import UCCouple2
import UCJ2

/-! UCGap (D2 step 26, 12 Dec 2026; hand-written): the coordinate gaps of Lemma 5.1 (manuscript, Section 5) ARE the local
gaps of Lemma 4.2 (a) for the law of Q_k with the sign coupling, hence ≥ 0 once F ≥ 0 on the square ((I1) R ≥ 0 and (I2)),
by Lemma 4.1. So the fibre inequality holds WITHOUT the gap hypothesis, with s_k = P(A_k = 1) in the conditioned family.
  * `e_eq`: e_k = H(A_k | A_<k) = E h(Q_k);  `sQ_eq`: s_k := E Q_k = P(A_k = 1);
  * `EF_nonneg`: E_{μ⊗μ} F(Q_k, Q_k') = U_k + qL t_k² - 2 s_k e_k ≥ 0 (expand4);
  * `Ws_sum_sign`, `copy_marg`, `V_ciid`: the sign coupling is a CIID coupling of the law of Q_k (latent = earlier signs);
  * `EKJ_coord`: V_k - L E[t_Z²] = E_K J ≥ 0 (Lemma 4.1); `t_avg` + Jensen: t_k² ≤ E[t_Z²];
  * `coord_gap`: g_k = U_k + q V_k - 2 s_k e_k ≥ 0;  `fibre_ineq_uncond`, `fibre_ineq_I12`. -/

open Real Finset

namespace UCGap
open UCEntropy UCProto UCCouple

noncomputable def sQ (n : ℕ) (p : (Fin n → Bool) → ℝ) (k : ℕ) : ℝ := ∑ a, law p (pre n k) a * Q n p k a
noncomputable def tQ (τ L : ℝ) (n : ℕ) (p : (Fin n → Bool) → ℝ) (k : ℕ) : ℝ :=
  ∑ a, law p (pre n k) a * UCJ.phi τ L (Q n p k a)

lemma hh_eq (z : ℝ) : UCJ.hh z = binEntropy z := by
  simp only [UCJ.hh, Real.binEntropy, Real.log_inv]; ring

lemma e_eq (n : ℕ) (p : (Fin n → Bool) → ℝ) (k : ℕ) :
    condEnt p (co n k) (pre n k) = ∑ a, law p (pre n k) a * binEntropy (Q n p k a) := by
  rw [condEnt_bool]; rfl

/-- s_k = E Q_k is the abundance P(A_k = 1) -/
lemma sQ_eq (n : ℕ) (p : (Fin n → Bool) → ℝ) (hp : ∀ ω, 0 ≤ p ω) (k : ℕ) : sQ n p k = law p (co n k) true := by
  have h1 : ∀ a, law p (pre n k) a * Q n p k a = law (UCEntropy.restrict p (co n k) true) (pre n k) a := by
    intro a; unfold Q
    rcases eq_or_ne (law p (pre n k) a) 0 with h | h
    · have h0 := law_nonneg (restrict_nonneg hp (co n k) true) (pre n k) a
      have h2 := law_restrict_le hp (co n k) (pre n k) a true
      rw [h] at h2 ⊢; rw [zero_mul]; linarith
    · field_simp
  unfold sQ; simp only [h1]; rw [law_sum]; unfold law UCEntropy.restrict; rw [sum_filter]

lemma expand4 {ι : Type*} (s : Finset ι) (P X Y H : ι → ℝ) (G : ι → ι → ℝ) (c : ℝ) :
    ∑ a ∈ s, ∑ b ∈ s, P a * P b * (G a b + c * Y a * Y b - X b * H a - X a * H b)
      = ∑ a ∈ s, ∑ b ∈ s, P a * P b * G a b + c * (∑ a ∈ s, P a * Y a) ^ 2
        - 2 * (∑ a ∈ s, P a * X a) * (∑ a ∈ s, P a * H a) := by
  have e1 : (∑ a ∈ s, P a * Y a) ^ 2 = ∑ a ∈ s, ∑ b ∈ s, (P a * Y a) * (P b * Y b) := by rw [sq, sum_mul_sum]
  have e2 : (∑ a ∈ s, P a * X a) * (∑ a ∈ s, P a * H a) = ∑ a ∈ s, ∑ b ∈ s, (P a * X a) * (P b * H b) :=
    sum_mul_sum _ _ _ _
  have e3 : (∑ a ∈ s, P a * H a) * (∑ a ∈ s, P a * X a) = ∑ a ∈ s, ∑ b ∈ s, (P a * H a) * (P b * X b) :=
    sum_mul_sum _ _ _ _
  have e4 : 2 * (∑ a ∈ s, P a * X a) * (∑ a ∈ s, P a * H a)
      = (∑ a ∈ s, P a * X a) * (∑ a ∈ s, P a * H a) + (∑ a ∈ s, P a * H a) * (∑ a ∈ s, P a * X a) := by ring
  rw [e4, e1, e2, e3]
  simp only [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  apply sum_congr rfl; intro a _; apply sum_congr rfl; intro b _; ring

/-- Lemma 4.2 (a), the EF part, for the law of Q_k: E F(Q_k, Q_k') = U_k + qL t_k² - 2 s_k e_k ≥ 0 when F ≥ 0. -/
theorem EF_nonneg (n : ℕ) (p : (Fin n → Bool) → ℝ) (hp : ∀ ω, 0 ≤ p ω) (k : ℕ) (τ L q : ℝ)
    (hF : ∀ x y : ℝ, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
      0 ≤ binEntropy (x * y) + q * L * UCJ.phi τ L x * UCJ.phi τ L y - y * binEntropy x - x * binEntropy y) :
    0 ≤ U n p k + q * L * tQ τ L n p k ^ 2 - 2 * sQ n p k * condEnt p (co n k) (pre n k) := by
  have h := expand4 univ (fun a => law p (pre n k) a) (fun a => Q n p k a) (fun a => UCJ.phi τ L (Q n p k a))
    (fun a => binEntropy (Q n p k a)) (fun a b => binEntropy (Q n p k a * Q n p k b)) (q * L)
  rw [e_eq]; unfold U tQ sQ
  rw [← h]
  apply sum_nonneg; intro a _; apply sum_nonneg; intro b _
  obtain ⟨a0, a1⟩ := Q_mem n p hp k a
  obtain ⟨b0, b1⟩ := Q_mem n p hp k b
  have hf := hF _ _ a0 a1 b0 b1
  refine mul_nonneg (mul_nonneg (law_nonneg hp _ _) (law_nonneg hp _ _)) ?_
  linarith [hf]

/-- the triple splitting of the coupling space: (sign, copy 1, copy 2) -/
def tri (k : ℕ) : (Fin k → Bool) × (Fin k → Bool) × (Fin k → Bool) ≃ (Fin k → B3) where
  toFun z := fun i => (z.2.1 i, z.2.2 i, z.1 i)
  invFun c := (fun i => (c i).2.2, fun i => (c i).1, fun i => (c i).2.1)
  left_inv _ := rfl
  right_inv _ := rfl

lemma sum_tri (k : ℕ) (f : (Fin k → B3) → ℝ) :
    ∑ c, f c = ∑ σ : Fin k → Bool, ∑ x : Fin k → Bool, ∑ y : Fin k → Bool, f (fun i => (x i, y i, σ i)) := by
  rw [← Fintype.sum_equiv (tri k) (fun z => f (tri k z)) f (fun _ => rfl)]
  simp only [Fintype.sum_prod_type]; rfl

/-- the single-copy weight given the signs -/
noncomputable def mu (n : ℕ) (p : (Fin n → Bool) → ℝ) (δ : ℝ) (k : ℕ) (σ x : Fin k → Bool) : ℝ :=
  Ws n p δ k (fun i => (x i, σ i))

lemma Bk_sum (r : ℝ) : ∑ b, Bk r b = 1 := by
  rw [Fintype.sum_bool]; simp only [Bk, Bool.cond_true, Bool.cond_false]; ring

lemma Ws_sum_sign (n : ℕ) (p : (Fin n → Bool) → ℝ) (δ : ℝ) :
    ∀ (k : ℕ) (σ : Fin k → Bool), ∑ x : Fin k → Bool, mu n p δ k σ x = 1
  | 0, σ => by simp [mu, Ws, Wt]
  | k + 1, σ => by
    unfold mu
    rw [sum_snoc]
    have hz : ∀ (y : Fin k → Bool) (b : Bool),
        (fun i => ((Fin.snoc (α := fun _ => Bool) y b : Fin (k + 1) → Bool) i, σ i))
          = Fin.snoc (α := fun _ => Bool × Bool) (fun i => (y i, Fin.init σ i)) (b, σ (Fin.last k)) := by
      intro y b; funext i; refine Fin.lastCases ?_ (fun i => ?_) i <;> simp [Fin.init]
    have hW : ∀ (y : Fin k → Bool) (b : Bool),
        Ws n p δ (k + 1) (Fin.snoc (α := fun _ => Bool × Bool) (fun i => (y i, Fin.init σ i)) (b, σ (Fin.last k)))
          = mu n p δ k (Fin.init σ) y * Bk (rr δ (σ (Fin.last k)) (Q n p k y)) b := by
      intro y b; unfold Ws mu Ws; rw [Wt_snoc]
    simp only [hz, hW, ← mul_sum, Bk_sum, mul_one]
    exact Ws_sum_sign n p δ k (Fin.init σ)

lemma mu_nonneg (n : ℕ) (p : (Fin n → Bool) → ℝ) (hp : ∀ ω, 0 ≤ p ω) {δ : ℝ} (hδ0 : -1 ≤ δ) (hδ1 : δ ≤ 1)
    (k : ℕ) (σ x : Fin k → Bool) : 0 ≤ mu n p δ k σ x := by
  unfold mu Ws
  apply Wt_nonneg; intro j c b
  obtain ⟨q0, q1⟩ := Q_mem n p hp j (fun i => (c i).1)
  obtain ⟨r0, r1⟩ := rr_mem hδ0 hδ1 q0 q1 b.2
  exact Bk_nonneg r0 r1 b.1

lemma Wc_tri (n : ℕ) (p : (Fin n → Bool) → ℝ) (δ : ℝ) (k : ℕ) (σ x y : Fin k → Bool) :
    Wc n p δ k (fun i => (x i, y i, σ i)) = (1 / 2) ^ k * mu n p δ k σ x * mu n p δ k σ y := by
  rw [Wc_ciid]; rfl

/-- each copy has the law of A_<k: averaging the sign weights gives P(A_<k = x) -/
theorem copy_marg (n : ℕ) (p : (Fin n → Bool) → ℝ) (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1) (δ : ℝ) (k : ℕ)
    (hk : k ≤ n) (x : Fin k → Bool) :
    ∑ σ : Fin k → Bool, (1 / 2 : ℝ) ^ k * mu n p δ k σ x = law p (pre n k) x := by
  rw [← copy_law n p hp hp1 δ true k hk x, sum_tri]
  apply sum_congr rfl; intro σ _
  have h : ∀ x1 x2 : Fin k → Bool,
      (if mj true (fun i => (x1 i, x2 i, σ i)) = x then Wc n p δ k (fun i => (x1 i, x2 i, σ i)) else 0)
        = (if x1 = x then (1 / 2 : ℝ) ^ k * mu n p δ k σ x1 else 0) * mu n p δ k σ x2 := by
    intro x1 x2
    have hm : mj true (fun i => (x1 i, x2 i, σ i)) = x1 := rfl
    rw [hm, Wc_tri]; split_ifs <;> ring
  simp only [h, ← mul_sum, Ws_sum_sign, mul_one]
  simp

/-- V_k under the coupling, written with the latent signs -/
lemma V_ciid (n : ℕ) (p : (Fin n → Bool) → ℝ) (δ : ℝ) (k : ℕ) :
    V n p δ k = ∑ σ : Fin k → Bool, (1 / 2 : ℝ) ^ k * ∑ x : Fin k → Bool, ∑ y : Fin k → Bool,
      mu n p δ k σ x * mu n p δ k σ y * binEntropy (Iτ (δ ^ 2) (Q n p k x) (Q n p k y)) := by
  unfold V; rw [sum_tri]
  apply sum_congr rfl; intro σ _
  rw [mul_sum]; apply sum_congr rfl; intro x _
  rw [mul_sum]; apply sum_congr rfl; intro y _
  rw [Wc_tri]
  have hx : mj true (fun i => (x i, y i, σ i)) = x := rfl
  have hy : mj false (fun i => (x i, y i, σ i)) = y := rfl
  rw [hx, hy]; ring

noncomputable def tZ (τ L : ℝ) (n : ℕ) (p : (Fin n → Bool) → ℝ) (δ : ℝ) (k : ℕ) (σ : Fin k → Bool) : ℝ :=
  ∑ x : Fin k → Bool, mu n p δ k σ x * UCJ.phi τ L (Q n p k x)

/-- E_K J = V_k - L E[t_Z²] ≥ 0 (Lemma 4.1), τ = δ² ≤ 1/2 -/
theorem EKJ_coord (n : ℕ) (p : (Fin n → Bool) → ℝ) (hp : ∀ ω, 0 ≤ p ω) {δ : ℝ} (hδ0 : -1 ≤ δ) (hδ1 : δ ≤ 1)
    (hτ : δ ^ 2 ≤ 1 / 2) {L : ℝ} (hL : 0 < L) (k : ℕ) :
    0 ≤ V n p δ k - L * ∑ σ : Fin k → Bool, (1 / 2 : ℝ) ^ k * tZ (δ ^ 2) L n p δ k σ ^ 2 := by
  have hJ := UCJ.EKJ_nonneg univ univ (fun _ : Fin k → Bool => (1 / 2 : ℝ) ^ k) (mu n p δ k)
    (fun x => Q n p k x) (sq_nonneg δ) hτ hL (fun _ => by positivity) (mu_nonneg n p hp hδ0 hδ1 k)
    (fun x => (Q_mem n p hp k x).1) (fun x => (Q_mem n p hp k x).2)
  have e : V n p δ k - L * ∑ σ : Fin k → Bool, (1 / 2 : ℝ) ^ k * tZ (δ ^ 2) L n p δ k σ ^ 2
      = ∑ σ : Fin k → Bool, (1 / 2 : ℝ) ^ k * ∑ x : Fin k → Bool, ∑ y : Fin k → Bool,
        mu n p δ k σ x * mu n p δ k σ y * UCJ.J (δ ^ 2) L (Q n p k x) (Q n p k y) := by
    rw [V_ciid, mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl; intro σ _
    unfold tZ; rw [sq (∑ x : Fin k → Bool, mu n p δ k σ x * UCJ.phi (δ ^ 2) L (Q n p k x)), sum_mul_sum]
    simp only [mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl; intro x _; apply sum_congr rfl; intro y _
    simp only [UCJ.J, hh_eq, UCJ.I, Iτ]; ring
  rw [e]; exact hJ

/-- t_k = E t_Z -/
lemma t_avg (n : ℕ) (p : (Fin n → Bool) → ℝ) (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1) (δ τ L : ℝ) (k : ℕ)
    (hk : k ≤ n) : tQ τ L n p k = ∑ σ : Fin k → Bool, (1 / 2 : ℝ) ^ k * tZ τ L n p δ k σ := by
  unfold tQ tZ
  simp only [← copy_marg n p hp hp1 δ k hk, sum_mul, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl; intro σ _; apply sum_congr rfl; intro x _; ring

lemma half_pow_sum (k : ℕ) : ∑ _σ : Fin k → Bool, (1 / 2 : ℝ) ^ k = 1 := by
  rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]
  push_cast; rw [← mul_pow]; norm_num

/-- Jensen for a finite probability weight (as UCReduction.jensen_sq) -/
lemma jensen_sq' {ι : Type*} (S : Finset ι) (μ : ι → ℝ) (hμ : ∀ i ∈ S, 0 ≤ μ i) (h1 : ∑ i ∈ S, μ i = 1) (v : ι → ℝ) :
    (∑ i ∈ S, μ i * v i) ^ 2 ≤ ∑ i ∈ S, μ i * v i ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq S (fun i => Real.sqrt (μ i)) (fun i => Real.sqrt (μ i) * v i)
  have e1 : ∑ i ∈ S, Real.sqrt (μ i) * (Real.sqrt (μ i) * v i) = ∑ i ∈ S, μ i * v i :=
    Finset.sum_congr rfl (fun i hi => by rw [← mul_assoc, Real.mul_self_sqrt (hμ i hi)])
  have e2 : ∑ i ∈ S, Real.sqrt (μ i) ^ 2 = 1 := by
    rw [← h1]; exact Finset.sum_congr rfl (fun i hi => Real.sq_sqrt (hμ i hi))
  have e3 : ∑ i ∈ S, (Real.sqrt (μ i) * v i) ^ 2 = ∑ i ∈ S, μ i * v i ^ 2 :=
    Finset.sum_congr rfl (fun i hi => by rw [mul_pow, Real.sq_sqrt (hμ i hi)])
  rw [e1, e2, e3, one_mul] at h
  exact h

/-- THE COORDINATE GAP (Lemma 4.2 (a) for the law of Q_k under the sign coupling): g_k ≥ 0 -/
theorem coord_gap (n : ℕ) (p : (Fin n → Bool) → ℝ) (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1)
    {δ : ℝ} (hδ0 : -1 ≤ δ) (hδ1 : δ ≤ 1) (hτ : δ ^ 2 ≤ 1 / 2) {L q : ℝ} (hL : 0 < L) (hq : 0 ≤ q)
    (hF : ∀ x y : ℝ, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
      0 ≤ binEntropy (x * y) + q * L * UCJ.phi (δ ^ 2) L x * UCJ.phi (δ ^ 2) L y - y * binEntropy x - x * binEntropy y)
    (k : ℕ) (hk : k ≤ n) :
    0 ≤ U n p k + q * V n p δ k - 2 * sQ n p k * condEnt p (co n k) (pre n k) := by
  have hEF := EF_nonneg n p hp k (δ ^ 2) L q hF
  have hJ := EKJ_coord n p hp hδ0 hδ1 hτ hL k
  have hvar : tQ (δ ^ 2) L n p k ^ 2 ≤ ∑ σ : Fin k → Bool, (1 / 2 : ℝ) ^ k * tZ (δ ^ 2) L n p δ k σ ^ 2 := by
    rw [t_avg n p hp hp1 δ (δ ^ 2) L k hk]
    exact jensen_sq' univ (fun _ => (1 / 2 : ℝ) ^ k) (fun _ _ => by positivity) (half_pow_sum k) _
  exact UCJ.gap_nonneg q L _ _ _ _ _ _ hEF hJ hq hL.le hvar

/-- THE FIBRE INEQUALITY WITHOUT THE GAP HYPOTHESIS: s_k = P(A_k = 1 | A_<N = a) (`sQ_eq`), F ≥ 0 on the square. -/
theorem fibre_ineq_uncond (n N : ℕ) (hN : N ≤ n) (S : Finset (Fin n → Bool))
    (hcl : ∀ a ∈ S, ∀ b ∈ S, (fun i => a i && b i) ∈ S) (a : Fin N → Bool)
    (ha : (S.filter (fun ω => pre n N ω = a)).Nonempty) {δ : ℝ} (hδ0 : -1 ≤ δ) (hδ1 : δ ≤ 1) (hτ : δ ^ 2 ≤ 1 / 2)
    {L : ℝ} (hL : 0 < L) (q m : ℝ) (hq : 0 ≤ q) (hm : 1 + q = 2 * m)
    (hF : ∀ x y : ℝ, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
      0 ≤ binEntropy (x * y) + q * L * UCJ.phi (δ ^ 2) L x * UCJ.phi (δ ^ 2) L y - y * binEntropy x - x * binEntropy y) :
    let Sa := S.filter (fun ω => pre n N ω = a)
    let pa : (Fin n → Bool) → ℝ := fun ω => if ω ∈ Sa then 1 / (Sa.card : ℝ) else 0
    ∑ k ∈ Ico N n, (sQ n pa k - m) * condEnt pa (co n k) (pre n k) ≤ 0 := by
  intro Sa pa
  obtain ⟨hpa, hpa1, _⟩ := unif_facts n Sa ha
  have h := fibre_ineq n N hN S hcl a ha hδ0 hδ1 q m hq hm (sQ n pa)
  exact h (fun k hk => coord_gap n pa hpa hpa1 hδ0 hδ1 hτ hL hq hF k (mem_range.mp hk).le)

/-- F ≥ 0 on the square from (I1) R ≥ 0 and (I2) F ≥ κ_F [φ(x) R(y) + φ(y) R(x)], κ_F ≥ 0 -/
lemma F_nonneg_I12 {τ L q κF : ℝ} (R : ℝ → ℝ) (hκ : 0 ≤ κF) (hR : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → 0 ≤ R x)
    (hI2 : ∀ x y : ℝ, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
      κF * (UCJ.phi τ L x * R y + UCJ.phi τ L y * R x)
        ≤ binEntropy (x * y) + q * L * UCJ.phi τ L x * UCJ.phi τ L y - y * binEntropy x - x * binEntropy y) :
    ∀ x y : ℝ, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
      0 ≤ binEntropy (x * y) + q * L * UCJ.phi τ L x * UCJ.phi τ L y - y * binEntropy x - x * binEntropy y := by
  intro x y x0 x1 y0 y1
  have h1 : 0 ≤ UCJ.phi τ L x := Real.sqrt_nonneg _
  have h2 : 0 ≤ UCJ.phi τ L y := Real.sqrt_nonneg _
  have h3 := mul_nonneg h1 (hR y y0 y1)
  have h4 := mul_nonneg h2 (hR x x0 x1)
  exact le_trans (mul_nonneg hκ (add_nonneg h3 h4)) (hI2 x y x0 x1 y0 y1)

/-- the fibre inequality from the inputs (I1), (I2) as stated hypotheses -/
theorem fibre_ineq_I12 (n N : ℕ) (hN : N ≤ n) (S : Finset (Fin n → Bool))
    (hcl : ∀ a ∈ S, ∀ b ∈ S, (fun i => a i && b i) ∈ S) (a : Fin N → Bool)
    (ha : (S.filter (fun ω => pre n N ω = a)).Nonempty) {δ : ℝ} (hδ0 : -1 ≤ δ) (hδ1 : δ ≤ 1) (hτ : δ ^ 2 ≤ 1 / 2)
    {L : ℝ} (hL : 0 < L) (q m κF : ℝ) (hq : 0 ≤ q) (hm : 1 + q = 2 * m) (R : ℝ → ℝ) (hκ : 0 ≤ κF)
    (hR : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → 0 ≤ R x)
    (hI2 : ∀ x y : ℝ, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
      κF * (UCJ.phi (δ ^ 2) L x * R y + UCJ.phi (δ ^ 2) L y * R x)
        ≤ binEntropy (x * y) + q * L * UCJ.phi (δ ^ 2) L x * UCJ.phi (δ ^ 2) L y - y * binEntropy x - x * binEntropy y) :
    let Sa := S.filter (fun ω => pre n N ω = a)
    let pa : (Fin n → Bool) → ℝ := fun ω => if ω ∈ Sa then 1 / (Sa.card : ℝ) else 0
    ∑ k ∈ Ico N n, (sQ n pa k - m) * condEnt pa (co n k) (pre n k) ≤ 0 :=
  fibre_ineq_uncond n N hN S hcl a ha hδ0 hδ1 hτ hL q m hq hm (F_nonneg_I12 R hκ hR hI2)

end UCGap

#print axioms UCGap.sQ_eq
#print axioms UCGap.EF_nonneg
#print axioms UCGap.copy_marg
#print axioms UCGap.EKJ_coord
#print axioms UCGap.coord_gap
#print axioms UCGap.fibre_ineq_uncond
#print axioms UCGap.fibre_ineq_I12
