import UCThm62d2
import UCPrefixLaw

/-! UCOrder (D2 step 33, 12 Dec 2026; hand-written): Theorem 6.2 (d) input (b), PREFIX ORDER -> EVERY ORDER.
For an order σ of the n coordinates (σ k = the k-th coordinate) put rv σ ω = (ω (σ 0), ..., ω (σ (n-1))); its law is
pσ σ p ν = p (ν ∘ σ⁻¹). With f(T) = H(A_T) (`fH`, A_T = the masked vector `mask T ω`):
  * `ent_pre`:  H_{pσ}(first g coordinates) = f(S g σ)            (S g σ = UCPrefixLaw.S, the g-prefix of σ);
  * `cond_tr`:  H_{pσ}(A_{σ i'} | first N) = f(S N σ + i) - f(S N σ)  (i = σ i');
  * `TCg_order`: TCg n N g (pσ σ p) = sum_{i in S g σ \ S N σ} (f(S + i) - f S) - (f(S g σ) - f S), S = S N σ;
  * `real13_1_tc_order`: (13.1) for EVERY order σ (union-closed family, the image family under rv σ is union-closed,
    `unif_image`), with the κ-term as the set function of S N σ, S g σ;
  * `real13_1_phi_order`: g = n: the order-σ (13.1) contains UCThm62d3.Phi(S N σ) exactly;
  * `avg_order_13_1`: averaged over a uniform order σ and N ~ Bin(n, 1 - t) (input (c) = UCPrefixLaw.avg_fixed_orders):
      E_{σ,N}[ sum_{k>=N} aT(σ) + D (f G - f S) - bm (n - |S|) ] + (bm n - D f G) t + D δ(t) - κ (δ(t) - t δ'(t)) ≤ 0.
Still assumed (named): the bracket average of the aT terms (T-side/bracket averages), (I8) (hI8), F ≥ 0 on the box (hFb). -/

open Real Finset

namespace UCOrder
open UCEntropy UCProto UCFibre UCThm62d UCThm62d2 UCSubset

/-- the order-σ vector: (rv σ ω) k = ω (σ k). -/
def rv {n : ℕ} (σ : Equiv.Perm (Fin n)) (ω : Fin n → Bool) : Fin n → Bool := fun k => ω (σ k)

/-- the inverse relabelling as an equivalence. -/
def E {n : ℕ} (σ : Equiv.Perm (Fin n)) : (Fin n → Bool) ≃ (Fin n → Bool) where
  toFun ν := fun i => ν (σ.symm i)
  invFun ω := rv σ ω
  left_inv ν := by funext k; simp [rv]
  right_inv ω := by funext i; simp [rv]

lemma rv_E {n : ℕ} (σ : Equiv.Perm (Fin n)) (ν : Fin n → Bool) : rv σ (E σ ν) = ν := by
  show (fun k => ν (σ.symm (σ k))) = ν
  funext k; simp

/-- the law of the order-σ vector. -/
def pσ {n : ℕ} (σ : Equiv.Perm (Fin n)) (p : (Fin n → Bool) → ℝ) : (Fin n → Bool) → ℝ :=
  fun ν => p (fun i => ν (σ.symm i))

/-- A_T as the masked vector. -/
def mask {n : ℕ} (T : Finset (Fin n)) (ω : Fin n → Bool) : Fin n → Bool := fun i => if i ∈ T then ω i else false

/-- f(T) = H(A_T). -/
noncomputable def fH {n : ℕ} (p : (Fin n → Bool) → ℝ) (T : Finset (Fin n)) : ℝ := ent p (mask T)

theorem law_tr {n : ℕ} (σ : Equiv.Perm (Fin n)) (p : (Fin n → Bool) → ℝ) {γ : Type*} [DecidableEq γ]
    (F : (Fin n → Bool) → γ) (c : γ) : law (pσ σ p) F c = law p (fun ω => F (rv σ ω)) c := by
  unfold law
  rw [sum_filter, sum_filter]
  exact Fintype.sum_equiv (E σ) _ _ (fun ν => by dsimp only; simp only [rv_E] <;> rfl)

theorem ent_tr {n : ℕ} (σ : Equiv.Perm (Fin n)) (p : (Fin n → Bool) → ℝ) {γ : Type*} [Fintype γ] [DecidableEq γ]
    (F : (Fin n → Bool) → γ) : ent (pσ σ p) F = ent p (fun ω => F (rv σ ω)) := by
  unfold ent
  exact sum_congr rfl (fun b _ => by rw [law_tr])

theorem ent_pre {n : ℕ} (σ : Equiv.Perm (Fin n)) {p : (Fin n → Bool) → ℝ} (hp : ∀ ω, 0 ≤ p ω) (g : ℕ) :
    ent (pσ σ p) (pre n g) = fH p (UCPrefixLaw.S g σ) := by
  rw [ent_tr]
  unfold fH
  refine ent_congr hp (fun ω => pre n g (rv σ ω)) (mask (UCPrefixLaw.S g σ))
    (fun a i => if h : ((σ.symm i : Fin n) : ℕ) < g then a ⟨_, h⟩ else false)
    (fun m j => if h : (j : ℕ) < n then m (σ ⟨j, h⟩) else false) ?_ ?_
  · intro ω; funext i
    simp only [mask, UCPrefixLaw.mem_S]
    split_ifs with h1 <;> first | rfl | simp [pre, rv]
  · intro ω; funext j
    simp only [pre, rv, mask]
    split_ifs with h1 h2 <;> first | rfl | exact absurd ((UCPrefixLaw.mem_S g σ _).2 (by simp)) h2

theorem ent_pair {n : ℕ} (σ : Equiv.Perm (Fin n)) {p : (Fin n → Bool) → ℝ} (hp : ∀ ω, 0 ≤ p ω) (N : ℕ) (i : Fin n) :
    ent (pσ σ p) (fun ν => (pre n N ν, co n ((σ.symm i : Fin n) : ℕ) ν)) = fH p (insert i (UCPrefixLaw.S N σ)) := by
  rw [ent_tr]
  unfold fH
  refine ent_congr hp (fun ω => (pre n N (rv σ ω), co n ((σ.symm i : Fin n) : ℕ) (rv σ ω)))
    (mask (insert i (UCPrefixLaw.S N σ)))
    (fun ab x => if x = i then ab.2 else if h : ((σ.symm x : Fin n) : ℕ) < N then ab.1 ⟨_, h⟩ else false)
    (fun m => (fun j : Fin N => if h : (j : ℕ) < n then m (σ ⟨j, h⟩) else false, m i)) ?_ ?_
  · intro ω; funext x
    simp only [mask, mem_insert, UCPrefixLaw.mem_S]
    by_cases hx : x = i
    · subst hx; simp [co, rv]
    · simp only [hx, false_or, ↓reduceIte]
      split_ifs with h1 <;> first | rfl | simp [pre, rv]
  · intro ω
    refine Prod.ext ?_ ?_
    · funext j
      simp only [pre, rv, mask, mem_insert, UCPrefixLaw.mem_S]
      split_ifs with h1 h2 <;> first | rfl | (exfalso; apply h2; right; simp)
    · simp [co, rv, mask]

theorem cond_tr {n : ℕ} (σ : Equiv.Perm (Fin n)) {p : (Fin n → Bool) → ℝ} (hp : ∀ ω, 0 ≤ p ω) (N : ℕ) (i : Fin n) :
    condEnt (pσ σ p) (co n ((σ.symm i : Fin n) : ℕ)) (pre n N)
      = fH p (insert i (UCPrefixLaw.S N σ)) - fH p (UCPrefixLaw.S N σ) := by
  have hq : ∀ ν, 0 ≤ pσ σ p ν := fun ν => hp _
  have h := chain_rule hq (pre n N) (co n ((σ.symm i : Fin n) : ℕ))
  rw [ent_pair σ hp N i, ent_pre σ hp N] at h
  linarith

theorem sum_reindex {n N g : ℕ} (hgn : g ≤ n) (σ : Equiv.Perm (Fin n)) (φ : ℕ → ℝ) :
    ∑ k ∈ Ico N g, φ k = ∑ i ∈ UCPrefixLaw.S g σ \ UCPrefixLaw.S N σ, φ ((σ.symm i : Fin n) : ℕ) := by
  symm
  refine sum_bij' (fun i _ => ((σ.symm i : Fin n) : ℕ))
    (fun k hk => σ ⟨k, lt_of_lt_of_le (mem_Ico.1 hk).2 hgn⟩) ?_ ?_ ?_ ?_ ?_
  · intro i hi
    rw [mem_sdiff, UCPrefixLaw.mem_S, UCPrefixLaw.mem_S] at hi
    rw [mem_Ico]; exact ⟨not_lt.1 hi.2, hi.1⟩
  · intro k hk
    rw [mem_sdiff, UCPrefixLaw.mem_S, UCPrefixLaw.mem_S]
    simp only [Equiv.symm_apply_apply]
    exact ⟨(mem_Ico.1 hk).2, not_lt.2 (mem_Ico.1 hk).1⟩
  · intro i _; simp
  · intro k _; simp
  · intro i _; rfl

/-- the conditional total correlation of the order-σ block, as a set function of S N σ and S g σ. -/
theorem TCg_order {n N g : ℕ} (hgn : g ≤ n) (σ : Equiv.Perm (Fin n)) {p : (Fin n → Bool) → ℝ} (hp : ∀ ω, 0 ≤ p ω) :
    TCg n N g (pσ σ p) = ∑ i ∈ UCPrefixLaw.S g σ \ UCPrefixLaw.S N σ,
        (fH p (insert i (UCPrefixLaw.S N σ)) - fH p (UCPrefixLaw.S N σ))
      - (fH p (UCPrefixLaw.S g σ) - fH p (UCPrefixLaw.S N σ)) := by
  unfold TCg
  rw [sum_reindex hgn σ, ent_pre σ hp g, ent_pre σ hp N]
  simp only [cond_tr σ hp N]

theorem S_univ {n : ℕ} (σ : Equiv.Perm (Fin n)) : UCPrefixLaw.S n σ = univ := by
  ext i; simp [UCPrefixLaw.mem_S]

theorem unif_image {n : ℕ} (σ : Equiv.Perm (Fin n)) (Fam : Finset (Fin n → Bool)) :
    unif (Fam.image (rv σ)) = pσ σ (unif Fam) := by
  have hinj : Function.Injective (rv σ) := by
    intro a b h; funext i; have := congrFun h (σ.symm i); simpa [rv] using this
  funext ν
  unfold unif pσ
  rw [card_image_of_injective _ hinj]
  have hmem : ν ∈ Fam.image (rv σ) ↔ (fun i => ν (σ.symm i)) ∈ Fam := by
    rw [mem_image]
    constructor
    · rintro ⟨ω, hω, rfl⟩
      have e : (fun i => rv σ ω (σ.symm i)) = ω := by funext i; simp [rv]
      rw [e]; exact hω
    · intro h; exact ⟨_, h, by funext k; simp [rv]⟩
  by_cases h : (fun i => ν (σ.symm i)) ∈ Fam
  · rw [if_pos (hmem.2 h)]; exact (if_pos h).symm
  · rw [if_neg (fun h' => h (hmem.1 h'))]; exact (if_neg h).symm

/-- (13.1) for EVERY order σ: the prefix-order theorem `real13_1_tc_uc` applied to the reordered family. -/
theorem real13_1_tc_order {n : ℕ} (σ : Equiv.Perm (Fin n)) {N g : ℕ} (hNg : N ≤ g) (hgn : g ≤ n)
    (Fam : Finset (Fin n → Bool)) (hFam : Fam.Nonempty)
    (hcl : ∀ a ∈ Fam, ∀ b ∈ Fam, (fun i => a i && b i) ∈ Fam) {δ : ℝ} (hδ0 : -1 ≤ δ) (hδ1 : δ ≤ 1) (hτ : δ ^ 2 ≤ 1 / 2)
    {L : ℝ} (hL : 0 < L) (q m : ℝ) (hq : 0 ≤ q) (hm : 1 + q = 2 * m)
    (hFb : ∀ x y : ℝ, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
      0 ≤ binEntropy (x * y) + q * L * UCJ.phi (δ ^ 2) L x * UCJ.phi (δ ^ 2) L y - y * binEntropy x - x * binEntropy y)
    (hp : ∀ ω, 0 ≤ unif Fam ω) (hp1 : ∑ ω, unif Fam ω = 1) {κ C : ℝ} {R : ℝ → ℝ} (hI8 : UCThm62c.I8 κ C R) :
    ∑ k ∈ Ico N g, aT n (pσ σ (unif Fam)) C R m k
      - κ * (∑ i ∈ UCPrefixLaw.S g σ \ UCPrefixLaw.S N σ,
          (fH (unif Fam) (insert i (UCPrefixLaw.S N σ)) - fH (unif Fam) (UCPrefixLaw.S N σ))
          - (fH (unif Fam) (UCPrefixLaw.S g σ) - fH (unif Fam) (UCPrefixLaw.S N σ)))
      + ∑ k ∈ Ico g n, tT n (pσ σ (unif Fam)) m k ≤ 0 := by
  have hcl' : ∀ a ∈ Fam.image (rv σ), ∀ b ∈ Fam.image (rv σ), (fun i => a i && b i) ∈ Fam.image (rv σ) := by
    intro a ha b hb
    rw [mem_image] at ha hb ⊢
    obtain ⟨a', ha', rfl⟩ := ha
    obtain ⟨b', hb', rfl⟩ := hb
    exact ⟨_, hcl a' ha' b' hb', rfl⟩
  have hp' : ∀ ν, 0 ≤ unif (Fam.image (rv σ)) ν := by rw [unif_image]; exact fun ν => hp _
  have hp1' : ∑ ν, unif (Fam.image (rv σ)) ν = 1 := by
    rw [unif_image, ← hp1]; exact Fintype.sum_equiv (E σ) _ _ (fun ν => rfl)
  have h := real13_1_tc_uc hNg hgn (Fam.image (rv σ)) (hFam.image _) hcl' hδ0 hδ1 hτ hL q m hq hm hFb hp' hp1' hI8
  rw [unif_image, TCg_order hgn σ hp] at h
  exact h

/-- G = all coordinates: the order-σ (13.1) contains UCThm62d3.Phi at S = the N-prefix of σ. -/
theorem real13_1_phi_order {n : ℕ} (σ : Equiv.Perm (Fin n)) {N : ℕ} (hN : N ≤ n)
    (Fam : Finset (Fin n → Bool)) (hFam : Fam.Nonempty)
    (hcl : ∀ a ∈ Fam, ∀ b ∈ Fam, (fun i => a i && b i) ∈ Fam) {δ : ℝ} (hδ0 : -1 ≤ δ) (hδ1 : δ ≤ 1) (hτ : δ ^ 2 ≤ 1 / 2)
    {L : ℝ} (hL : 0 < L) (q m : ℝ) (hq : 0 ≤ q) (hm : 1 + q = 2 * m)
    (hFb : ∀ x y : ℝ, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
      0 ≤ binEntropy (x * y) + q * L * UCJ.phi (δ ^ 2) L x * UCJ.phi (δ ^ 2) L y - y * binEntropy x - x * binEntropy y)
    (hp : ∀ ω, 0 ≤ unif Fam ω) (hp1 : ∑ ω, unif Fam ω = 1) {κ C : ℝ} {R : ℝ → ℝ} (hI8 : UCThm62c.I8 κ C R)
    (D bm : ℝ) :
    ∑ k ∈ Ico N n, aT n (pσ σ (unif Fam)) C R m k
      + D * (fH (unif Fam) univ - fH (unif Fam) (UCPrefixLaw.S N σ)) - bm * ((n : ℝ) - (UCPrefixLaw.S N σ).card)
      + UCThm62d3.Phi n (fH (unif Fam)) D κ bm (UCPrefixLaw.S N σ) ≤ 0 := by
  have h := real13_1_tc_order σ hN le_rfl Fam hFam hcl hδ0 hδ1 hτ hL q m hq hm hFb hp hp1 hI8
  rw [Finset.Ico_self, sum_empty, S_univ] at h
  unfold UCThm62d3.Phi
  linarith

/-- Theorem 6.2 (d) at fixed Theta = t, averaged over a uniform order and N ~ Bin(n, 1 - t), for the union-closed
family itself: only the aT/bracket average is left as a named term. -/
theorem avg_order_13_1 {n : ℕ} (Fam : Finset (Fin n → Bool)) (hFam : Fam.Nonempty)
    (hcl : ∀ a ∈ Fam, ∀ b ∈ Fam, (fun i => a i && b i) ∈ Fam) {δ : ℝ} (hδ0 : -1 ≤ δ) (hδ1 : δ ≤ 1) (hτ : δ ^ 2 ≤ 1 / 2)
    {L : ℝ} (hL : 0 < L) (q m : ℝ) (hq : 0 ≤ q) (hm : 1 + q = 2 * m)
    (hFb : ∀ x y : ℝ, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
      0 ≤ binEntropy (x * y) + q * L * UCJ.phi (δ ^ 2) L x * UCJ.phi (δ ^ 2) L y - y * binEntropy x - x * binEntropy y)
    (hp : ∀ ω, 0 ≤ unif Fam ω) (hp1 : ∑ ω, unif Fam ω = 1) {κ C : ℝ} {R : ℝ → ℝ} (hI8 : UCThm62c.I8 κ C R)
    (D bm t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ∑ σ : Equiv.Perm (Fin n), ∑ N ∈ range (n + 1), (1 / n.factorial : ℝ) * UCProfile.bin n (1 - t) N *
        (∑ k ∈ Ico N n, aT n (pσ σ (unif Fam)) C R m k
          + D * (fH (unif Fam) univ - fH (unif Fam) (UCPrefixLaw.S N σ)) - bm * ((n : ℝ) - (UCPrefixLaw.S N σ).card))
      + ((bm * n - D * fH (unif Fam) univ) * t + D * delta n (fH (unif Fam)) t
          - κ * (delta n (fH (unif Fam)) t - t * delta' n (fH (unif Fam)) t)) ≤ 0 := by
  rw [← UCPrefixLaw.avg_fixed_orders n (fH (unif Fam)) D κ bm t, ← sum_add_distrib]
  apply sum_nonpos; intro σ _
  rw [← sum_add_distrib]
  apply sum_nonpos; intro N hN
  have hNn : N ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hN)
  have hw : 0 ≤ (1 / n.factorial : ℝ) * UCProfile.bin n (1 - t) N :=
    mul_nonneg (by positivity) (UCProfile.bin_nonneg n (by linarith) (by linarith) N)
  have h := real13_1_phi_order σ hNn Fam hFam hcl hδ0 hδ1 hτ hL q m hq hm hFb hp hp1 hI8 D bm
  rw [← mul_add]
  exact mul_nonpos_of_nonneg_of_nonpos hw (by linarith)

end UCOrder

#print axioms UCOrder.ent_pre
#print axioms UCOrder.cond_tr
#print axioms UCOrder.TCg_order
#print axioms UCOrder.unif_image
#print axioms UCOrder.real13_1_tc_order
#print axioms UCOrder.real13_1_phi_order
#print axioms UCOrder.avg_order_13_1
