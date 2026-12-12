import UCConcave
open Real
/-- planted red: the slope inequality reversed must not check -/
theorem red {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) (ht : t < 1) : t * log (1 - s) ≤ s * log (1 - t) :=
  UCReduction.key_slope hs hst ht
