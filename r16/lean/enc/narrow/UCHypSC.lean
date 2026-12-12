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
import UCHypSCr
import UCHypSCb
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-! D2 step 42: split after rc=142 (I/O stall, 2.9 s user in 1500 s); defs + hyp_of moved to UCHypSCb. -/
namespace UCHypSC
open Real

/-- the e369 root: sign change fr(a) > 0 > fr(b) (UCHypSCa) + UCHypSCr.root_of_signs (IVT). -/
theorem root_exists : ∃ r : ℝ, (6909077387254067/10000000000000000 : ℝ) ≤ r ∧ r ≤ (863634673406761/1250000000000000 : ℝ) ∧ fr r = 0 :=
  UCHypSCr.root_of_signs (6909077387254067/10000000000000000 : ℝ) (863634673406761/1250000000000000 : ℝ) (by norm_num) (by norm_num) (by norm_num) fr_a fr_b

/-- the e369 scalars: one root r of fr in [a, b] with Hyp S and the side conditions the C2 chain uses -/
theorem e369_hypSC (S : UCPW2.Sc) (hS : brOk S = true) :
    ∃ r : ℝ, (6909077387254067/10000000000000000 : ℝ) ≤ r ∧ r ≤ (863634673406761/1250000000000000 : ℝ) ∧ fr r = 0 ∧ UCPW2.Hyp S (qOf r) (Real.log 2) (δOf r) r ∧ 0 < qOf r ∧
      UCJ.phi (δOf r ^ 2) (Real.log 2) r = 1 ∧ -1 ≤ δOf r ∧ δOf r ≤ 1 ∧ δOf r ^ 2 ≤ 1 / 2 ∧
      qOf r * Real.log 2 = (1 - r) * Real.log (1 + r) := by
  obtain ⟨r, hra, hrb, hfr⟩ := root_exists
  obtain ⟨hτ0, hτ1, hδ2⟩ := tau_facts hra hrb
  have hr0 : 0 < r := by linarith
  have hr1 : 0 < 1 - r := by linarith
  have hr0' : r ≠ 0 := hr0.ne'
  have hr1' : 1 - r ≠ 0 := hr1.ne'
  have hL : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hq : 0 < qOf r := by
    unfold qOf; exact div_pos (mul_pos hr1 (Real.log_pos (by linarith))) hL
  have hI : UCJ.I (δOf r ^ 2) r r = 1 / 2 := by
    rw [hδ2]; unfold UCJ.I tauOf
    have : r ^ 2 * (1 - r) ^ 2 ≠ 0 := by positivity
    field_simp; ring
  have hh : UCJ.hh (1 / 2) = Real.log 2 := by
    unfold UCJ.hh; rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, one_div, Real.log_inv]; ring
  have hφ : UCJ.phi (δOf r ^ 2) (Real.log 2) r = 1 := by
    unfold UCJ.phi; rw [hI, hh, div_self hL.ne', Real.sqrt_one]
  have hδ0 : 0 ≤ δOf r := Real.sqrt_nonneg _
  have hδ1 : δOf r ≤ 1 := by
    by_contra hc; push_neg at hc
    have := mul_lt_mul' hc.le hc zero_le_one (by linarith)
    linarith [hδ2, hτ1]
  refine ⟨r, hra, hrb, hfr, hyp_of S hS r hra hrb, hq, hφ, by linarith, hδ1, by linarith, qL_eq r⟩

end UCHypSC

#print axioms UCHypSC.e369_hypSC
#print axioms UCHypSC.hyp_of
