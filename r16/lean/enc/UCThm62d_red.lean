import UCThm62d

/-! RED for UCThm62d (D2 step 30, 12 Dec 2026): (13.1) WITHOUT the fibre inequality. Theorem 6.2 (c) per coordinate
(`gs_le`), Lemma 6.1 on T (`t_le`) and the Ico split alone do not give (13.1); this file MUST fail (linarith). -/

open Real Finset

namespace UCThm62d_red
open UCEntropy UCProto UCFibre UCThm62c UCThm62d

theorem real13_1_nofib {n N g : ℕ} (hNg : N ≤ g) (hgn : g ≤ n) (p : (Fin n → Bool) → ℝ) (hp : ∀ ω, 0 ≤ p ω)
    (hp1 : ∑ ω, p ω = 1) {κ C : ℝ} {R : ℝ → ℝ} (hI8 : I8 κ C R) (m : ℝ) :
    ∑ k ∈ Ico N g, gsT n p N κ C R m k + ∑ k ∈ Ico g n, tT n p m k ≤ 0 := by
  have h1 := gs_le (N := N) hgn p hp hI8 m
  have h2 := t_le (N := N) hNg p hp hp1 m
  have hs := Finset.sum_Ico_consecutive (fibT n p N m) hNg hgn
  linarith

end UCThm62d_red
