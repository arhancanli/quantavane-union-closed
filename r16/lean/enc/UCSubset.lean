import Mathlib

/-! UCSubset (D2 step 26, 12 Dec 2026; hand-written): Lemma 5.2 (i) (Sadhu-Ursin Lemma 6.1 (i)): C_H(t) = δ(t) - t δ'(t).
For any set function f on the subsets of a d-set (f(T) = H(A_T)), with S_t containing each index independently with
probability 1 - t, i.e. P(S_t = T) = w(T, t) = (1-t)^|T| t^(d-|T|):
  δ(t) = E f(S_t) - (1 - t) f(G),
  C(t) = E [ ∑_{i ∉ S_t} (f(S_t ∪ i) - f(S_t)) - (f(G) - f(S_t)) ]   (= E TC(A_{G \ S_t} | A_{S_t}) for f = H(A_·)).
`hasDerivAt_delta`: δ has derivative δ'(t) = ∑_T w'(T, t) f(T) + f(G) at every t; `lemma52_i`: C(t) = δ(t) - t δ'(t).
The derivative of the subset expansion is computed exactly (HasDerivAt.sum), and the insert/erase bijection does the
double counting ∑_T w(T) ∑_{i ∉ T} f(T ∪ i) = ∑_T |T| (1-t)^(|T|-1) t^(d-|T|+1) f(T). -/

open Finset

namespace UCSubset

noncomputable def w (d : ℕ) (T : Finset (Fin d)) (t : ℝ) : ℝ := (1 - t) ^ T.card * t ^ (d - T.card)
noncomputable def w' (d : ℕ) (T : Finset (Fin d)) (t : ℝ) : ℝ :=
  -(T.card : ℝ) * (1 - t) ^ (T.card - 1) * t ^ (d - T.card) + ((d - T.card : ℕ) : ℝ) * (1 - t) ^ T.card * t ^ (d - T.card - 1)

noncomputable def delta (d : ℕ) (f : Finset (Fin d) → ℝ) (t : ℝ) : ℝ := ∑ T, w d T t * f T - (1 - t) * f univ
noncomputable def delta' (d : ℕ) (f : Finset (Fin d) → ℝ) (t : ℝ) : ℝ := ∑ T, w' d T t * f T + f univ
noncomputable def CH (d : ℕ) (f : Finset (Fin d) → ℝ) (t : ℝ) : ℝ :=
  ∑ T, w d T t * (∑ i ∈ univ \ T, (f (insert i T) - f T) - (f univ - f T))

lemma hasDerivAt_w (d : ℕ) (T : Finset (Fin d)) (t : ℝ) : HasDerivAt (w d T) (w' d T t) t := by
  have h1 : HasDerivAt (fun y : ℝ => (1 - y) ^ T.card) ((T.card : ℝ) * (1 - t) ^ (T.card - 1) * (-1)) t := by
    convert ((hasDerivAt_id' t).const_sub 1).pow T.card using 1 <;>
      first | rfl | (funext y; simp [Pi.pow_apply]) | ring | simp
  have h2 : HasDerivAt (fun y : ℝ => y ^ (d - T.card)) (((d - T.card : ℕ) : ℝ) * t ^ (d - T.card - 1)) t :=
    hasDerivAt_pow _ _
  have := h1.mul h2
  unfold w w'
  convert this using 1 <;> first | rfl | ring

theorem hasDerivAt_delta (d : ℕ) (f : Finset (Fin d) → ℝ) (t : ℝ) : HasDerivAt (delta d f) (delta' d f t) t := by
  have hE : HasDerivAt (fun y => ∑ T, w d T y * f T) (∑ T, w' d T t * f T) t := by
    convert HasDerivAt.sum (u := (univ : Finset (Finset (Fin d)))) (fun T _ => (hasDerivAt_w d T t).mul_const (f T))
      using 1 <;> first | rfl | (funext y; simp [Finset.sum_apply])
  have hL : HasDerivAt (fun y : ℝ => (1 - y) * f univ) ((-1) * f univ) t :=
    ((hasDerivAt_id' t).const_sub 1).mul_const (f univ)
  have := hE.sub hL
  unfold delta delta'
  convert this using 1 <;> first | rfl | ring

lemma w_sum (d : ℕ) (t : ℝ) : ∑ T, w d T t = 1 := by
  unfold w
  have := Finset.sum_pow_mul_eq_add_pow (1 - t) t (univ : Finset (Fin d))
  rw [powerset_univ, card_univ, Fintype.card_fin] at this
  rw [this]; simp

lemma t_pow (e : ℕ) (t : ℝ) : t * ((e : ℝ) * t ^ (e - 1)) = (e : ℝ) * t ^ e := by
  cases e with
  | zero => simp
  | succ e => simp only [Nat.add_sub_cancel]; push_cast; ring

lemma c_pow (c d : ℕ) (hc : c ≤ d) (t : ℝ) : (c : ℝ) * t ^ (d - (c - 1)) = (c : ℝ) * (t * t ^ (d - c)) := by
  cases c with
  | zero => simp
  | succ c => rw [show d - (c + 1 - 1) = d - (c + 1) + 1 by omega, pow_succ]; ring

lemma tw' (d : ℕ) (T : Finset (Fin d)) (t : ℝ) :
    t * w' d T t = -(T.card : ℝ) * ((1 - t) ^ (T.card - 1) * t ^ (d - (T.card - 1))) + ((d - T.card : ℕ) : ℝ) * w d T t := by
  have hc : T.card ≤ d := by simpa using card_le_univ T
  have a1 := t_pow (d - T.card) t
  have a2 := c_pow T.card d hc t
  unfold w' w
  linear_combination (1 - t) ^ T.card * a1 + (1 - t) ^ (T.card - 1) * a2

lemma ins_count (d : ℕ) (f : Finset (Fin d) → ℝ) (t : ℝ) :
    ∑ T, w d T t * ∑ i ∈ univ \ T, f (insert i T)
      = ∑ T : Finset (Fin d), (T.card : ℝ) * ((1 - t) ^ (T.card - 1) * t ^ (d - (T.card - 1))) * f T := by
  have l1 : ∀ T : Finset (Fin d), w d T t * ∑ i ∈ univ \ T, f (insert i T)
      = ∑ i, if i ∉ T then w d T t * f (insert i T) else 0 := by
    intro T; rw [mul_sum, sdiff_eq_filter, sum_filter]
  have l2 : ∀ T : Finset (Fin d), (T.card : ℝ) * ((1 - t) ^ (T.card - 1) * t ^ (d - (T.card - 1))) * f T
      = ∑ i, if i ∈ T then w d (T.erase i) t * f T else 0 := by
    intro T; rw [sum_ite_mem, univ_inter]
    rw [sum_congr rfl (fun i hi => show w d (T.erase i) t * f T
      = ((1 - t) ^ (T.card - 1) * t ^ (d - (T.card - 1))) * f T by unfold w; rw [card_erase_of_mem hi])]
    rw [sum_const, nsmul_eq_mul]; ring
  simp only [l1, l2]
  conv_lhs => rw [sum_comm]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl; intro i _
  rw [← sum_filter, ← sum_filter]
  apply sum_nbij' (insert i) (fun T => T.erase i)
  · intro T _; simp
  · intro T _; simp
  · intro T hT; simp only [mem_filter, mem_univ, true_and] at hT; exact erase_insert hT
  · intro T hT; simp only [mem_filter, mem_univ, true_and] at hT; exact insert_erase hT
  · intro T hT; simp only [mem_filter, mem_univ, true_and] at hT; rw [erase_insert hT]

/-- LEMMA 5.2 (i): C_H(t) = δ(t) - t δ'(t), with δ' the derivative of δ (`hasDerivAt_delta`). -/
theorem lemma52_i (d : ℕ) (f : Finset (Fin d) → ℝ) (t : ℝ) : CH d f t = delta d f t - t * delta' d f t := by
  have hcard : ∀ T : Finset (Fin d), ∑ i ∈ univ \ T, f T = ((d - T.card : ℕ) : ℝ) * f T := by
    intro T; rw [sum_const, card_univ_diff, Fintype.card_fin, nsmul_eq_mul]
  calc CH d f t
      = ∑ T, w d T t * ∑ i ∈ univ \ T, f (insert i T)
        + ∑ T : Finset (Fin d), (-(w d T t * (((d - T.card : ℕ) : ℝ) * f T)) - w d T t * f univ + w d T t * f T) := by
        unfold CH; rw [← sum_add_distrib]; apply sum_congr rfl; intro T _
        rw [sum_sub_distrib, hcard]; ring
    _ = ∑ T : Finset (Fin d), (w d T t * f T - t * (w' d T t * f T) - w d T t * f univ) := by
        rw [ins_count, ← sum_add_distrib]; apply sum_congr rfl; intro T _
        rw [show t * (w' d T t * f T) = (t * w' d T t) * f T by ring, tw']; ring
    _ = ∑ T, w d T t * f T - t * ∑ T, w' d T t * f T - (∑ T, w d T t) * f univ := by
        rw [sum_sub_distrib, sum_sub_distrib, mul_sum, sum_mul]
    _ = delta d f t - t * delta' d f t := by rw [w_sum]; unfold delta delta'; ring

end UCSubset

#print axioms UCSubset.hasDerivAt_delta
#print axioms UCSubset.lemma52_i
