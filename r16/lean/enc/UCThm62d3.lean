import UCSubset
import UCProfile

/-! UCThm62d3 (D2 step 31, 12 Dec 2026; hand-written): Theorem 6.2 (d) = NOTEBOOK 13.3 (e), the average of (13.1) over
(pi, N) at a FIXED Theta = t, at the set-function level.
For f(T) = H(A_T) on the subsets T of G (|G| = d) and S = the first N elements of pi, the (13.1) G-side quantity of one
realisation is
  Phi(S) = sum_{G\S} (-D e_i + b_m m) - kappa TC(A_{G\S} | A_S)
         = -D (f G - f S) + bm (d - |S|) - kappa (sum_{i not in S} (f(S + i) - f S) - (f G - f S)),
because sum_{G\S} e_i = H(A_{G\S}|A_S) = f G - f S for every internal order and H(A_i|A_S) = f(S + i) - f S.
INPUT (c) (not in Lean here): for pi uniform and N ~ Bin(d, 1 - t), S has the product law w(T, t) = (1-t)^|T| t^(d-|T|).
`avg_fixed`: E_{S ~ w(., t)} Phi(S) = (bm d - D f G) t + D delta(t) - kappa (delta(t) - t delta'(t))   (uses Lemma 5.2 (i)).
`lin_part`: with bm = (t0 + D) e* and Delta H = f G - d e*: bm d - D f G = t0 f G - (t0 + D) Delta H. -/

open Finset

namespace UCThm62d3
open UCSubset

/-- the G-side (13.1) quantity of one realisation with S = T, as a set function. -/
noncomputable def Phi (d : ℕ) (f : Finset (Fin d) → ℝ) (D κ bm : ℝ) (T : Finset (Fin d)) : ℝ :=
  -D * (f univ - f T) + bm * ((d : ℝ) - T.card) - κ * (∑ i ∈ univ \ T, (f (insert i T) - f T) - (f univ - f T))

/-- E|S_t| = d (1 - t). -/
theorem ES_card (d : ℕ) (t : ℝ) : ∑ T : Finset (Fin d), w d T t * (T.card : ℝ) = d * (1 - t) := by
  rw [show (∑ T : Finset (Fin d), w d T t * (T.card : ℝ))
      = ∑ T ∈ (univ : Finset (Fin d)).powerset, (fun k : ℕ => (1 - t) ^ k * t ^ (d - k) * (k : ℝ)) T.card by
    rw [powerset_univ] <;> rfl]
  rw [sum_powerset_apply_card (fun k : ℕ => (1 - t) ^ k * t ^ (d - k) * (k : ℝ)), card_univ, Fintype.card_fin, ← UCProfile.bin_mean d (1 - t)]
  apply sum_congr rfl; intro m _
  unfold UCProfile.bin; rw [sub_sub_cancel, nsmul_eq_mul]; ring

/-- Theorem 6.2 (d), average over (pi, N) at fixed Theta = t. -/
theorem avg_fixed (d : ℕ) (f : Finset (Fin d) → ℝ) (D κ bm t : ℝ) :
    ∑ T, w d T t * Phi d f D κ bm T
      = (bm * d - D * f univ) * t + D * delta d f t - κ * (delta d f t - t * delta' d f t) := by
  rw [← lemma52_i]
  have key : ∀ T : Finset (Fin d), w d T t * Phi d f D κ bm T
      = (bm * d - D * f univ) * w d T t + D * (w d T t * f T) - bm * (w d T t * (T.card : ℝ))
        - κ * (w d T t * (∑ i ∈ univ \ T, (f (insert i T) - f T) - (f univ - f T))) := by
    intro T; unfold Phi; ring
  rw [sum_congr rfl (fun T _ => key T), sum_sub_distrib, sum_sub_distrib, sum_add_distrib, ← mul_sum, ← mul_sum,
    ← mul_sum, ← mul_sum, w_sum, ES_card]
  unfold CH delta; ring

theorem lin_part (d : ℕ) (D t0 es bm HG : ℝ) (hbm : bm = (t0 + D) * es) :
    bm * d - D * HG = t0 * HG - (t0 + D) * (HG - d * es) := by
  subst hbm; ring

/-- delta(1) = f(empty) (= H(A_empty) = 0 for entropy). -/
theorem delta_one (d : ℕ) (f : Finset (Fin d) → ℝ) (hf0 : f ∅ = 0) : delta d f 1 = 0 := by
  unfold delta w
  rw [Finset.sum_eq_single ∅]
  · simp [hf0]
  · intro T _ hT
    have : T.card ≠ 0 := by rwa [Ne, card_eq_zero]
    simp [zero_pow this, hT]
  · intro h; exact absurd (mem_univ _) h

end UCThm62d3

#print axioms UCThm62d3.ES_card
#print axioms UCThm62d3.avg_fixed
#print axioms UCThm62d3.lin_part
#print axioms UCThm62d3.delta_one
