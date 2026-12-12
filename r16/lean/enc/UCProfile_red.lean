import UCProfile
open Real Finset UCProfile
-- RED: Lemma 5.2 (iii) with the slope a0 - 1/2 replaced by a0 - 1/3
example (d : ℕ) (a0 es : ℝ) (ha0 : 0 ≤ a0) (ha1 : a0 ≤ 1) (a : ℕ → ℝ) :
    let w : ℕ → ℝ := fun j => ∑ m ∈ range (d + 1), (if j < m then bin d (1 - a0) m else 0)
    let δ := ∑ j ∈ range d, a j * w j - (1 - a0) * ∑ j ∈ range d, a j
    δ ≤ (a0 - 1 / 3) * (∑ j ∈ range d, a j - d * es) + 1 / 2 * ∑ j ∈ range d, |a j - es| :=
  (lemma52_iii d a0 es ha0 ha1 a).2
