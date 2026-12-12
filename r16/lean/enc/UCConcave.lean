import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! Union-closed reduction, Lemma 4.4 of the paper (= SELF_CONTAINED Sec. 3.4, SU Lemma lem:prodred), D2 step 22,
12 Dec 2026, hand-written. G(u) = e^u h(e^{-u}) is concave on [0, ∞) (h = Real.binEntropy, nats).
Route: G'(u) = -e^u log(1 - e^{-u}) on u > 0 (HasDerivAt; the identity is pure ring algebra), and G' is antitone because
t ↦ -log(1 - t)/t is monotone on (0,1) (concavity of log: 1 - s = (1 - s/t)·1 + (s/t)(1 - t)); then
Mathlib's AntitoneOn.concaveOn_of_deriv. Consequence: G(u) + G(v) ≤ 2 G((u+v)/2), which is the inequality
y h(x) + x h(y) ≤ 2 √(xy) h(√(xy)) at x = e^{-u}, y = e^{-v}. -/

open Real Set

namespace UCReduction

noncomputable abbrev Gfun (u : ℝ) : ℝ := exp u * binEntropy (exp (-u))

lemma Gfun_hasDerivAt {u : ℝ} (hu : 0 < u) : HasDerivAt Gfun (-(exp u * log (1 - exp (-u)))) u := by
  have ht0 : exp (-u) ≠ 0 := (exp_pos _).ne'
  have ht1 : exp (-u) ≠ 1 := by
    have : exp (-u) < 1 := by rw [← exp_zero]; exact exp_lt_exp.2 (by linarith)
    exact this.ne
  have h1 : HasDerivAt (fun u => exp (-u)) (-exp (-u)) u := by
    simpa using (hasDerivAt_neg u).exp
  have hb : HasDerivAt binEntropy (log (1 - exp (-u)) - log (exp (-u))) (exp (-u)) := hasDerivAt_binEntropy ht0 ht1
  have h2 : HasDerivAt (binEntropy ∘ fun u => exp (-u)) ((log (1 - exp (-u)) - log (exp (-u))) * (-exp (-u))) u :=
    hb.comp u h1
  have h3 := (hasDerivAt_exp u).mul h2
  have e : -(exp u * log (1 - exp (-u))) = exp u * binEntropy (exp (-u))
      + exp u * ((log (1 - exp (-u)) - log (exp (-u))) * (-exp (-u))) := by
    rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub]
    simp only [negMulLog_def]
    ring
  rw [e]
  exact h3

/-- -log(1-t)/t is monotone: s log(1 - t) ≤ t log(1 - s) for 0 < s ≤ t < 1 -/
lemma key_slope {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) (ht : t < 1) : s * log (1 - t) ≤ t * log (1 - s) := by
  have htp : 0 < t := hs.trans_le hst
  have hc := (strictConcaveOn_log_Ioi.concaveOn).2 (show (1 : ℝ) ∈ Ioi 0 by norm_num)
    (show 1 - t ∈ Ioi (0 : ℝ) by simp only [mem_Ioi]; linarith)
    (show 0 ≤ 1 - s / t by rw [sub_nonneg, div_le_one htp]; exact hst)
    (show 0 ≤ s / t by positivity) (show 1 - s / t + s / t = 1 by ring)
  simp only [smul_eq_mul, log_one, mul_zero, zero_add, mul_one] at hc
  have e : 1 - s / t + s / t * (1 - t) = 1 - s := by field_simp; ring
  rw [e] at hc
  have h4 := mul_le_mul_of_nonneg_left hc htp.le
  have e2 : t * (s / t * log (1 - t)) = s * log (1 - t) := by field_simp
  linarith

theorem Gfun_concave : ConcaveOn ℝ (Ici 0) Gfun := by
  apply AntitoneOn.concaveOn_of_deriv (convex_Ici 0)
  · exact Continuous.continuousOn (by fun_prop)
  · rw [interior_Ici]; intro u hu; exact (Gfun_hasDerivAt hu).differentiableAt.differentiableWithinAt
  · rw [interior_Ici]
    intro u hu v hv huv
    rw [(Gfun_hasDerivAt hv).deriv, (Gfun_hasDerivAt hu).deriv]
    have hu' : 0 < u := hu
    have hs : 0 < exp (-v) := exp_pos _
    have hst : exp (-v) ≤ exp (-u) := exp_le_exp.2 (by linarith)
    have ht : exp (-u) < 1 := by rw [← exp_zero]; exact exp_lt_exp.2 (by linarith)
    have k := key_slope hs hst ht
    have hpos : 0 < exp u * exp v := by positivity
    have h5 := mul_le_mul_of_nonneg_left k hpos.le
    have e1 : exp u * exp v * (exp (-v) * log (1 - exp (-u))) = exp u * log (1 - exp (-u)) := by
      rw [show exp u * exp v * (exp (-v) * log (1 - exp (-u))) = exp u * (exp v * exp (-v)) * log (1 - exp (-u)) by ring,
        ← exp_add]
      simp
    have e2 : exp u * exp v * (exp (-u) * log (1 - exp (-v))) = exp v * log (1 - exp (-v)) := by
      rw [show exp u * exp v * (exp (-u) * log (1 - exp (-v))) = (exp u * exp (-u)) * exp v * log (1 - exp (-v)) by ring,
        ← exp_add]
      simp
    linarith

/-- Lemma 4.4 midpoint form: G(u) + G(v) ≤ 2 G((u+v)/2) for u, v ≥ 0. -/
theorem Gfun_midpoint {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) : Gfun u + Gfun v ≤ 2 * Gfun ((u + v) / 2) := by
  have h := Gfun_concave.2 (show u ∈ Ici (0 : ℝ) from hu) (show v ∈ Ici (0 : ℝ) from hv)
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  simp only [smul_eq_mul] at h
  have e : 1 / 2 * u + 1 / 2 * v = (u + v) / 2 := by ring
  rw [e] at h
  linarith

end UCReduction

#print axioms UCReduction.Gfun_concave
#print axioms UCReduction.Gfun_midpoint
#print axioms UCReduction.key_slope
