import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! Union-closed round 16, reduction piece R1 (hand-written, D2 step 20, 12 Dec 2026): Lemma 6.1 of r13/SELF_CONTAINED.md v6
(= NOTEBOOK Lemma 13.1) in FINITE form: for a finite probability space (weights w > 0 summing to 1 on s), a partition given by
blk (the sigma-field S), Q = q >= 0 and any K = k >= 0 (the paper uses k = h(q)):
  E[E[Q|S] K] = sum over blocks b of (sum_b w q)(sum_b w k)/(sum_b w) >= (E sqrt(Q K))^2.
Proof: Cauchy-Schwarz inside each block (Finset.sum_mul_sq_le_sq_mul_sq), then Sedrakyan over the blocks
(Finset.sq_sum_div_le_sum_sq_div) and the fibre decomposition (Finset.sum_fiberwise_of_maps_to). -/
namespace UCReduction
open Finset

theorem cs_block {ι : Type*} (s : Finset ι) (w q k : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i) (hq : ∀ i ∈ s, 0 ≤ q i)
    (hk : ∀ i ∈ s, 0 ≤ k i) :
    (∑ i ∈ s, w i * Real.sqrt (q i * k i)) ^ 2 ≤ (∑ i ∈ s, w i * q i) * (∑ i ∈ s, w i * k i) := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq s (fun i => Real.sqrt (w i * q i)) (fun i => Real.sqrt (w i * k i))
  have e1 : ∑ i ∈ s, Real.sqrt (w i * q i) * Real.sqrt (w i * k i) = ∑ i ∈ s, w i * Real.sqrt (q i * k i) := by
    refine Finset.sum_congr rfl (fun i hi => ?_)
    rw [← Real.sqrt_mul (mul_nonneg (hw i hi) (hq i hi)), show w i * q i * (w i * k i) = w i ^ 2 * (q i * k i) by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (hw i hi)]
  have e2 : ∑ i ∈ s, Real.sqrt (w i * q i) ^ 2 = ∑ i ∈ s, w i * q i :=
    Finset.sum_congr rfl (fun i hi => Real.sq_sqrt (mul_nonneg (hw i hi) (hq i hi)))
  have e3 : ∑ i ∈ s, Real.sqrt (w i * k i) ^ 2 = ∑ i ∈ s, w i * k i :=
    Finset.sum_congr rfl (fun i hi => Real.sq_sqrt (mul_nonneg (hw i hi) (hk i hi)))
  rw [e1, e2, e3] at h
  exact h

/-- Lemma 6.1, finite form -/
theorem lemma61 {ι β : Type*} [DecidableEq β] (s : Finset ι) (blk : ι → β) (w q k : ι → ℝ) (hw : ∀ i ∈ s, 0 < w i)
    (hw1 : ∑ i ∈ s, w i = 1) (hq : ∀ i ∈ s, 0 ≤ q i) (hk : ∀ i ∈ s, 0 ≤ k i) :
    (∑ i ∈ s, w i * Real.sqrt (q i * k i)) ^ 2 ≤
      ∑ b ∈ s.image blk, (∑ i ∈ s.filter (fun i => blk i = b), w i * q i) *
        (∑ i ∈ s.filter (fun i => blk i = b), w i * k i) / (∑ i ∈ s.filter (fun i => blk i = b), w i) := by
  set t := s.image blk
  have hmap : ∀ i ∈ s, blk i ∈ t := fun i hi => Finset.mem_image_of_mem blk hi
  have hW : ∀ b ∈ t, 0 < ∑ i ∈ s.filter (fun i => blk i = b), w i := by
    intro b hb
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hb
    exact Finset.sum_pos (fun j hj => hw j (Finset.mem_filter.mp hj).1) ⟨i, Finset.mem_filter.mpr ⟨hi, rfl⟩⟩
  have hsum : ∀ f : ι → ℝ, ∑ b ∈ t, ∑ i ∈ s.filter (fun i => blk i = b), f i = ∑ i ∈ s, f i :=
    fun f => Finset.sum_fiberwise_of_maps_to hmap f
  have sed := Finset.sq_sum_div_le_sum_sq_div t (fun b => ∑ i ∈ s.filter (fun i => blk i = b), w i * Real.sqrt (q i * k i)) hW
  rw [hsum, hsum, hw1, div_one] at sed
  refine le_trans sed (Finset.sum_le_sum (fun b hb => ?_))
  have hf : ∀ i ∈ s.filter (fun i => blk i = b), i ∈ s := fun i hi => (Finset.mem_filter.mp hi).1
  have cs := cs_block (s.filter (fun i => blk i = b)) w q k (fun i hi => (hw i (hf i hi)).le) (fun i hi => hq i (hf i hi))
    (fun i hi => hk i (hf i hi))
  exact div_le_div_of_nonneg_right cs (hW b hb).le

end UCReduction

#print axioms UCReduction.lemma61
