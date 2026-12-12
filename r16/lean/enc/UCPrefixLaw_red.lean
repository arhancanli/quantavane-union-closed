import UCThm62d3

/-! UCPrefixLaw (D2 step 32, 12 Dec 2026; hand-written): Theorem 6.2 (d) input (c), the COUPLING.
A uniformly random order pi of the d coordinates (pi k = the k-th coordinate) and an independent N ~ Bin(d, 1 - t)
give the prefix S = {pi 0, ..., pi (N-1)} the product law w(T, t) = (1-t)^|T| t^(d-|T|):
  `prefix_law_joint`: sum_pi sum_{n <= d} (1/d!) Bin(d, 1-t)(n) [S(pi, n) = T] = w d T t   for every T.
Proof: c n T = #{pi : S(pi, n) = T} is 0 unless |T| = n (`c_zero`), is invariant under T -> tau T (`c_map`, pi -> tau pi),
hence constant on each layer (`exists_perm`, Equiv.extendSubtype), and sums to d! (`c_sum`), so c n T * C(d, n) = d!.
`avg_prefix`: E_{pi,N} Phi(S) = sum_T w d T t Phi(T) for every set function Phi; `avg_fixed_orders`: UCThm62d3.avg_fixed
with the prefix of a random order in place of the assumed product law (input (c) discharged). -/

open Finset

namespace UCPrefixLaw_red
open UCSubset

/-- the first n coordinates of the order σ (σ k = the k-th coordinate). -/
def S {d : ℕ} (n : ℕ) (σ : Equiv.Perm (Fin d)) : Finset (Fin d) :=
  univ.filter (fun i => ((σ.symm i : Fin d) : ℕ) ≤ n) -- PLANTED: prefix of length n+1

/-- number of orders whose n-prefix is T. -/
def c {d : ℕ} (n : ℕ) (T : Finset (Fin d)) : ℕ := (univ.filter (fun σ : Equiv.Perm (Fin d) => S n σ = T)).card

theorem S_card {d : ℕ} (n : ℕ) (σ : Equiv.Perm (Fin d)) : (S n σ).card = min d n := by
  have h : S n σ = (univ.filter (fun k : Fin d => (k : ℕ) < n)).map σ.toEmbedding := by
    ext i
    simp only [S, mem_filter, mem_univ, true_and, mem_map, Equiv.coe_toEmbedding]
    constructor
    · intro h; exact ⟨σ.symm i, h, σ.apply_symm_apply i⟩
    · rintro ⟨k, hk, rfl⟩; simpa using hk
  rw [h, card_map, Fin.card_filter_val_lt]

theorem mem_S {d : ℕ} (n : ℕ) (σ : Equiv.Perm (Fin d)) (i : Fin d) : i ∈ S n σ ↔ ((σ.symm i : Fin d) : ℕ) < n := by
  simp [S]

theorem S_mul {d : ℕ} (n : ℕ) (τ σ : Equiv.Perm (Fin d)) : S n (τ * σ) = (S n σ).map τ.toEmbedding := by
  have e : ∀ i, (τ * σ).symm i = σ.symm (τ.symm i) := fun i => rfl
  ext i
  rw [mem_S, e, mem_map]
  constructor
  · intro h; exact ⟨τ.symm i, (mem_S n σ _).2 h, τ.apply_symm_apply i⟩
  · rintro ⟨k, hk, rfl⟩
    rw [mem_S] at hk
    simpa using hk

theorem map_inv {d : ℕ} (τ : Equiv.Perm (Fin d)) (T : Finset (Fin d)) :
    (T.map τ.toEmbedding).map τ⁻¹.toEmbedding = T := by
  ext i; simp [Equiv.Perm.inv_def]

theorem c_map {d : ℕ} (n : ℕ) (τ : Equiv.Perm (Fin d)) (T : Finset (Fin d)) :
    c n (T.map τ.toEmbedding) = c n T := by
  unfold c
  refine card_bij' (fun σ _ => τ⁻¹ * σ) (fun σ _ => τ * σ) ?_ ?_ ?_ ?_
  · intro σ hσ
    simp only [mem_filter, mem_univ, true_and] at hσ ⊢
    rw [S_mul, hσ, map_inv]
  · intro σ hσ
    simp only [mem_filter, mem_univ, true_and] at hσ ⊢
    rw [S_mul, hσ]
  · intro σ _; simp
  · intro σ _; simp

theorem exists_perm {d : ℕ} (T T' : Finset (Fin d)) (h : T.card = T'.card) :
    ∃ τ : Equiv.Perm (Fin d), T.map τ.toEmbedding = T' := by
  have hc : Fintype.card {x // x ∈ T} = Fintype.card {x // x ∈ T'} := by simp [h]
  let e : {x // x ∈ T} ≃ {x // x ∈ T'} := Fintype.equivOfCardEq hc
  refine ⟨Equiv.extendSubtype e, ?_⟩
  apply eq_of_subset_of_card_le
  · intro y hy
    rw [mem_map] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    exact Equiv.extendSubtype_mem e x hx
  · rw [card_map, h]

theorem c_eq {d n : ℕ} (T T' : Finset (Fin d)) (h : T.card = T'.card) : c n T = c n T' := by
  obtain ⟨τ, rfl⟩ := exists_perm T T' h
  exact (c_map n τ T).symm

theorem c_zero {d n : ℕ} (T : Finset (Fin d)) (h : T.card ≠ min d n) : c n T = 0 := by
  unfold c
  rw [card_eq_zero, filter_eq_empty_iff]
  intro σ _ hσ
  rw [← hσ, S_card] at h
  exact h rfl

theorem c_sum {d : ℕ} (n : ℕ) : ∑ T : Finset (Fin d), (c n T : ℝ) = (d.factorial : ℝ) := by
  have : ∑ T : Finset (Fin d), c n T = d.factorial := by
    unfold c
    rw [← card_eq_sum_card_fiberwise (f := S n) (s := univ) (t := univ) (fun _ _ => mem_univ _)]
    rw [card_univ, Fintype.card_perm, Fintype.card_fin]
  exact_mod_cast this

theorem c_val {d n : ℕ} (hn : n ≤ d) (T : Finset (Fin d)) (hT : T.card = n) :
    (c n T : ℝ) * (d.choose n : ℝ) = d.factorial := by
  rw [← c_sum n]
  have hsplit : ∑ T' : Finset (Fin d), (c n T' : ℝ) = ∑ T' ∈ powersetCard n (univ : Finset (Fin d)), (c n T' : ℝ) := by
    symm
    apply sum_subset (subset_univ _)
    intro T' _ hT'
    rw [mem_powersetCard] at hT'
    have hne : T'.card ≠ min d n := by
      rw [min_eq_right hn]; intro h; exact hT' ⟨subset_univ _, h⟩
    simp [c_zero T' hne]
  rw [hsplit]
  have hconst : ∀ T' ∈ powersetCard n (univ : Finset (Fin d)), (c n T' : ℝ) = c n T := fun T' hT' => by
    rw [c_eq T' T (by rw [(mem_powersetCard.1 hT').2, hT])]
  rw [sum_congr rfl hconst, sum_const, card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- input (c): the n-prefix of a uniform order with N ~ Bin(d, 1 - t), law at the level of c. -/
theorem prefix_law (d : ℕ) (t : ℝ) (T : Finset (Fin d)) :
    ∑ n ∈ range (d + 1), UCProfile.bin d (1 - t) n * ((c n T : ℝ) / d.factorial) = w d T t := by
  have hle : T.card ≤ d := by simpa using card_le_univ T
  rw [sum_eq_single T.card]
  · have hv := c_val hle T rfl
    have hch : (d.choose T.card : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hle).ne'
    have hf : (d.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos d).ne'
    have hq : (c T.card T : ℝ) / d.factorial = 1 / d.choose T.card := by
      rw [div_eq_div_iff hf hch, one_mul, hv]
    unfold UCProfile.bin w
    rw [sub_sub_cancel, hq]
    field_simp
  · intro n hn hne
    have hn' : n ≤ d := Nat.lt_succ_iff.1 (mem_range.1 hn)
    rw [c_zero T (by rw [min_eq_right hn']; exact fun h => hne h.symm)]
    simp
  · intro h
    exact absurd (mem_range.2 (Nat.lt_succ_of_le hle)) h

/-- input (c), literal form: P_{pi uniform, N ~ Bin(d, 1-t)} (S(pi, N) = T) = w(T, t). -/
theorem prefix_law_joint (d : ℕ) (t : ℝ) (T : Finset (Fin d)) :
    ∑ σ : Equiv.Perm (Fin d), ∑ n ∈ range (d + 1),
      (1 / d.factorial : ℝ) * UCProfile.bin d (1 - t) n * (if S n σ = T then 1 else 0) = w d T t := by
  rw [sum_comm, ← prefix_law d t T]
  apply sum_congr rfl
  intro n _
  rw [← mul_sum, sum_boole]
  unfold c
  ring

/-- E_{pi, N} Phi(S(pi, N)) = sum_T w(T, t) Phi(T), for every set function Phi. -/
theorem avg_prefix (d : ℕ) (t : ℝ) (Φ : Finset (Fin d) → ℝ) :
    ∑ σ : Equiv.Perm (Fin d), ∑ n ∈ range (d + 1), (1 / d.factorial : ℝ) * UCProfile.bin d (1 - t) n * Φ (S n σ)
      = ∑ T, w d T t * Φ T := by
  have h1 : ∀ (σ : Equiv.Perm (Fin d)) (n : ℕ), (1 / d.factorial : ℝ) * UCProfile.bin d (1 - t) n * Φ (S n σ)
      = ∑ T, (1 / d.factorial : ℝ) * UCProfile.bin d (1 - t) n * (if S n σ = T then 1 else 0) * Φ T := by
    intro σ n
    rw [sum_eq_single (S n σ) (fun b _ hb => by rw [if_neg (Ne.symm hb)]; ring) (fun h => absurd (mem_univ _) h)]
    rw [if_pos rfl]; ring
  rw [sum_congr rfl (fun σ _ => sum_congr rfl (fun n _ => h1 σ n))]
  rw [sum_congr rfl (fun σ _ => sum_comm), sum_comm]
  apply sum_congr rfl
  intro T _
  rw [← prefix_law_joint d t T, sum_mul]
  apply sum_congr rfl
  intro σ _
  rw [sum_mul]

/-- Theorem 6.2 (d) at fixed Theta = t with input (c) discharged: the (13.1) G-side averaged over a uniform order
and N ~ Bin(d, 1 - t). -/
theorem avg_fixed_orders (d : ℕ) (f : Finset (Fin d) → ℝ) (D κ bm t : ℝ) :
    ∑ σ : Equiv.Perm (Fin d), ∑ n ∈ range (d + 1),
      (1 / d.factorial : ℝ) * UCProfile.bin d (1 - t) n * UCThm62d3.Phi d f D κ bm (S n σ)
      = (bm * d - D * f univ) * t + D * delta d f t - κ * (delta d f t - t * delta' d f t) := by
  rw [avg_prefix]
  exact UCThm62d3.avg_fixed d f D κ bm t

end UCPrefixLaw_red

#print axioms UCPrefixLaw_red.c_val
#print axioms UCPrefixLaw_red.prefix_law
#print axioms UCPrefixLaw_red.prefix_law_joint
#print axioms UCPrefixLaw_red.avg_prefix
#print axioms UCPrefixLaw_red.avg_fixed_orders
