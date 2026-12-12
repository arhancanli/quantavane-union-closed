import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Analysis.Convex.Jensen

/-! Union-closed round 16, reduction piece R16 (hand-written, D2 step 21, 12 Dec 2026): the domain constraint e <= h(s) of
Lemma 7.1 (D_T) and Lemma 7.4 (D_G): for a finite law of X in [0,1], E h(X) <= h(E X), by Jensen for the concave binary
entropy (natural logarithms, h = Real.binEntropy). -/
namespace UCReduction

theorem entropy_jensen {ι : Type*} (S : Finset ι) (w X : ι → ℝ) (hw : ∀ i ∈ S, 0 ≤ w i) (hw1 : ∑ i ∈ S, w i = 1)
    (hX : ∀ i ∈ S, X i ∈ Set.Icc (0 : ℝ) 1) :
    ∑ i ∈ S, w i * Real.binEntropy (X i) ≤ Real.binEntropy (∑ i ∈ S, w i * X i) := by
  have h := Real.strictConcave_binEntropy.concaveOn.le_map_sum hw hw1 hX
  simpa [smul_eq_mul] using h

end UCReduction

#print axioms UCReduction.entropy_jensen
