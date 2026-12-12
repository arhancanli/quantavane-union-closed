import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Bound
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import UCPW2s
import UCJ2
import UCHypSCa
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-! D2 step 40: Hyp SC for e369, part B (hyp_of, e369_hypSC); part A = UCHypSCa (log enclosures, fr signs, root). -/
namespace UCHypSC
open Real

noncomputable def tauOf (r : ℝ) : ℝ := (1 / 2 - r ^ 2) / (r ^ 2 * (1 - r) ^ 2)
noncomputable def δOf (r : ℝ) : ℝ := Real.sqrt (tauOf r)
noncomputable def qOf (r : ℝ) : ℝ := (1 - r) * Real.log (1 + r) / Real.log 2

/-- the rational checker on the scalar record S of the C2 certificate -/
def brOk (S : UCPW2.Sc) : Bool :=
  decide (S.R0 ≤ (6909077387254067/10000000000000000 : ℚ)) && decide ((863634673406761/1250000000000000 : ℚ) ≤ S.R1) && decide (0 ≤ S.T0) &&
  decide (S.T0 * ((6909077387254067/10000000000000000 : ℚ) * (1 - (6909077387254067/10000000000000000 : ℚ))) ^ 2 ≤ 1 / 2 - (863634673406761/1250000000000000 : ℚ) ^ 2) &&
  decide (1 / 2 - (6909077387254067/10000000000000000 : ℚ) ^ 2 ≤ S.T1 * ((863634673406761/1250000000000000 : ℚ) * (1 - (863634673406761/1250000000000000 : ℚ))) ^ 2) && decide ((69314718055994530941954836991/100000000000000000000000000000 : ℚ) ≤ S.L1) &&
  decide (S.Q0 ≤ (1 - (863634673406761/1250000000000000 : ℚ)) * (131316377060485589066242693427/250000000000000000000000000000 : ℚ)) && decide ((1 - (6909077387254067/10000000000000000 : ℚ)) * (525265508241943598204215400643/1000000000000000000000000000000 : ℚ) ≤ S.Q1)

theorem tau_facts {r : ℝ} (hra : (6909077387254067/10000000000000000 : ℝ) ≤ r) (hrb : r ≤ (863634673406761/1250000000000000 : ℝ)) :
    0 < tauOf r ∧ tauOf r ≤ 1 / 2 ∧ δOf r ^ 2 = tauOf r := by
  have h := UCJ.tau_bounds (r := r) (by linarith) (by linarith)
  exact ⟨h.1, h.2, Real.sq_sqrt h.1.le⟩

theorem qL_eq (r : ℝ) : qOf r * Real.log 2 = (1 - r) * Real.log (1 + r) := by
  have : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  unfold qOf; field_simp

/-- Hyp SC for EVERY r in [a, b], given the rational checker -/
theorem hyp_of (S : UCPW2.Sc) (hS : brOk S = true) (r : ℝ) (hra : (6909077387254067/10000000000000000 : ℝ) ≤ r) (hrb : r ≤ (863634673406761/1250000000000000 : ℝ)) :
    UCPW2.Hyp S (qOf r) (Real.log 2) (δOf r) r := by
  simp only [brOk, Bool.and_eq_true, decide_eq_true_eq] at hS
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := hS
  have h1' : (S.R0 : ℝ) ≤ (6909077387254067/10000000000000000 : ℝ) := by have hc := (Rat.cast_le (K := ℝ)).2 h1; push_cast at hc; linarith
  have h2' : ((863634673406761/1250000000000000 : ℝ) : ℝ) ≤ S.R1 := by have hc := (Rat.cast_le (K := ℝ)).2 h2; push_cast at hc; linarith
  have h3' : (0 : ℝ) ≤ S.T0 := by exact_mod_cast h3
  have h4' : (S.T0 : ℝ) * ((6909077387254067/10000000000000000 : ℝ) * (1 - (6909077387254067/10000000000000000 : ℝ))) ^ 2 ≤ 1 / 2 - (863634673406761/1250000000000000 : ℝ) ^ 2 := by have hc := (Rat.cast_le (K := ℝ)).2 h4; push_cast at hc; linarith
  have h5' : 1 / 2 - ((6909077387254067/10000000000000000 : ℝ) : ℝ) ^ 2 ≤ S.T1 * ((863634673406761/1250000000000000 : ℝ) * (1 - (863634673406761/1250000000000000 : ℝ))) ^ 2 := by have hc := (Rat.cast_le (K := ℝ)).2 h5; push_cast at hc; linarith
  have h6' : ((69314718055994530941954836991/100000000000000000000000000000 : ℝ) : ℝ) ≤ S.L1 := by have hc := (Rat.cast_le (K := ℝ)).2 h6; push_cast at hc; linarith
  have h7' : (S.Q0 : ℝ) ≤ (1 - (863634673406761/1250000000000000 : ℝ)) * (131316377060485589066242693427/250000000000000000000000000000 : ℝ) := by have hc := (Rat.cast_le (K := ℝ)).2 h7; push_cast at hc; linarith
  have h8' : (1 - (6909077387254067/10000000000000000 : ℝ)) * ((525265508241943598204215400643/1000000000000000000000000000000 : ℝ) : ℝ) ≤ S.Q1 := by have hc := (Rat.cast_le (K := ℝ)).2 h8; push_cast at hc; linarith
  obtain ⟨hτ0, _, hδ2⟩ := tau_facts hra hrb
  have hr0 : 0 < r := by linarith
  have hr1 : 0 < 1 - r := by linarith
  have hden : 0 < r ^ 2 * (1 - r) ^ 2 := by positivity
  have hsq : r ^ 2 * (1 - r) ^ 2 = (r * (1 - r)) ^ 2 := by ring
  have hp0 : 0 ≤ r * (1 - r) := by positivity
  have hpa : r * (1 - r) ≤ (6909077387254067/10000000000000000 : ℝ) * (1 - (6909077387254067/10000000000000000 : ℝ)) := by
    linarith [mul_nonneg (sub_nonneg.2 hra) (show (0 : ℝ) ≤ r + (6909077387254067/10000000000000000 : ℝ) - 1 by linarith)]
  have hpb : (863634673406761/1250000000000000 : ℝ) * (1 - (863634673406761/1250000000000000 : ℝ)) ≤ r * (1 - r) := by
    linarith [mul_nonneg (sub_nonneg.2 hrb) (show (0 : ℝ) ≤ (863634673406761/1250000000000000 : ℝ) + r - 1 by linarith)]
  have hb0 : (0 : ℝ) ≤ (863634673406761/1250000000000000 : ℝ) * (1 - (863634673406761/1250000000000000 : ℝ)) := by norm_num
  have hsa : (r * (1 - r)) ^ 2 ≤ ((6909077387254067/10000000000000000 : ℝ) * (1 - (6909077387254067/10000000000000000 : ℝ))) ^ 2 := by linarith [mul_le_mul hpa hpa hp0 (hp0.trans hpa)]
  have hsb : ((863634673406761/1250000000000000 : ℝ) * (1 - (863634673406761/1250000000000000 : ℝ))) ^ 2 ≤ (r * (1 - r)) ^ 2 := by linarith [mul_le_mul hpb hpb hb0 (hb0.trans hpb)]
  have hrb2 : r ^ 2 ≤ (863634673406761/1250000000000000 : ℝ) ^ 2 := by linarith [mul_le_mul hrb hrb hr0.le (show (0 : ℝ) ≤ (863634673406761/1250000000000000 : ℝ) by norm_num)]
  have hra2 : (6909077387254067/10000000000000000 : ℝ) ^ 2 ≤ r ^ 2 := by linarith [mul_le_mul hra hra (show (0 : ℝ) ≤ (6909077387254067/10000000000000000 : ℝ) by norm_num) hr0.le]
  have hlr : Real.log (1 + (6909077387254067/10000000000000000 : ℝ)) ≤ Real.log (1 + r) := Real.log_le_log (by norm_num) (by linarith)
  have hlr' : Real.log (1 + r) ≤ Real.log (1 + (863634673406761/1250000000000000 : ℝ)) := Real.log_le_log (by linarith) (by linarith)
  have hl0 : 0 ≤ Real.log (1 + r) := Real.log_nonneg (by linarith)
  have hpa0 := lpa_ge; have hpb0 := lpb_le
  refine ⟨by linarith, by linarith, ?_, ?_, Real.log_pos one_lt_two, by linarith [log2_le], ?_, ?_⟩
  · rw [hδ2, tauOf, le_div_iff₀ hden, hsq]
    linarith [mul_le_mul_of_nonneg_left hsa h3', h4', hrb2]
  · rw [hδ2, tauOf, div_le_iff₀ hden, hsq]
    have hT1 : (0 : ℝ) ≤ S.T1 := by
      have h5n := h5'; norm_num at h5n; linarith [h5n]
    linarith [mul_le_mul_of_nonneg_left hsb hT1, h5', hra2]
  · rw [qL_eq]
    have := mul_le_mul (show 1 - (863634673406761/1250000000000000 : ℝ) ≤ 1 - r by linarith) (show ((131316377060485589066242693427/250000000000000000000000000000 : ℝ) : ℝ) ≤ Real.log (1 + r) by linarith)
      (by norm_num) hr1.le
    linarith
  · rw [qL_eq]
    have := mul_le_mul (show 1 - r ≤ 1 - (6909077387254067/10000000000000000 : ℝ) by linarith) (show Real.log (1 + r) ≤ ((525265508241943598204215400643/1000000000000000000000000000000 : ℝ) : ℝ) by linarith)
      hl0 (by norm_num)
    linarith


end UCHypSC

#print axioms UCHypSC.hyp_of
