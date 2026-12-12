import UCHypSC
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
/-! RED for UCHypSC: the same proofs applied to FALSE conclusions; each must fail (rc=1).
red_fr_b_pos: fr(b) > 0 (false: fr(b) < 0) by the fr_a proof at b; red_sc: brOk on a record whose R1 = a - 1e-16 excludes the root. -/
namespace UCHypSC
theorem red_fr_b_pos : 0 < -(1 - (863634673406761/1250000000000000 : ℝ)) * Real.log (1 - (863634673406761/1250000000000000 : ℝ)) - (863634673406761/1250000000000000 : ℝ) * Real.log (1 + (863634673406761/1250000000000000 : ℝ)) := by
  have hA := encA; have hB := encB; have hX := encXb; have hY := encYb
  push_cast at hA hB hX hY
  rw [lpb, lmb, l27, l81]
  linarith [hA.1, hA.2, hB.1, hB.2, hX.1, hX.2, hY.1, hY.2]
theorem red_sc : brOk ⟨(6909077387254067/10000000000000000 : ℚ), (3454538693627033/5000000000000000 : ℚ), 0, 1, 0, 1, 1, 0, 0, 0⟩ = true := by decide +kernel
end UCHypSC
