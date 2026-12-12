import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Chebyshev

/-! Union-closed round 16, reduction pieces R11-R15 (hand-written, D2 step 21, 12 Dec 2026): the FINITE-LAW layers of
Lemma 4.2 and Section 7 of the written proof (v7). Every law in the reduction is the law of Q_i = P(A_i = 1 | A_<i) for a
finite family, so it has finite support: a law is (S, w, X) with w >= 0, sum w = 1; a CIID coupling is (Z, nu, mu_z) with
nu >= 0, sum nu = 1 and conditional laws mu_z on the same support. -/
namespace UCReductionRed
open Finset

/-- R13 = Jensen for the square (Lemma 4.2(b), E v^2 >= vbar^2), finite law. -/
theorem jensen_sq {ι : Type*} (S : Finset ι) (μ : ι → ℝ) (hμ : ∀ i ∈ S, 0 ≤ μ i) (h1 : ∑ i ∈ S, μ i = 1) (v : ι → ℝ) :
    ∑ i ∈ S, μ i * v i ^ 2 ≤ (∑ i ∈ S, μ i * v i) ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq S (fun i => Real.sqrt (μ i)) (fun i => Real.sqrt (μ i) * v i)
  have e1 : ∑ i ∈ S, Real.sqrt (μ i) * (Real.sqrt (μ i) * v i) = ∑ i ∈ S, μ i * v i :=
    Finset.sum_congr rfl (fun i hi => by rw [← mul_assoc, Real.mul_self_sqrt (hμ i hi)])
  have e2 : ∑ i ∈ S, Real.sqrt (μ i) ^ 2 = 1 := by
    rw [← h1]; exact Finset.sum_congr rfl (fun i hi => Real.sq_sqrt (hμ i hi))
  have e3 : ∑ i ∈ S, (Real.sqrt (μ i) * v i) ^ 2 = ∑ i ∈ S, μ i * v i ^ 2 :=
    Finset.sum_congr rfl (fun i hi => by rw [mul_pow, Real.sq_sqrt (hμ i hi)])
  rw [e1, e2, e3, one_mul] at h
  exact h

end UCReductionRed
