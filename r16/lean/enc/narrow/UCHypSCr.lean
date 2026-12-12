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
set_option maxHeartbeats 400000

/-! D2 step 41 (12 Dec 2026): the root step of Hyp SC, split out of UCHypSCa and made generic (imports Mathlib only).
For 0 ≤ a ≤ b < 1, if f(r) = -(1-r) log(1-r) - r log(1+r) has f(a) > 0 and f(b) < 0, then f has a root in [a, b]:
Mathlib's intermediate value theorem intermediate_value_Icc', continuity of f at each x of [a, b] by explicit
ContinuousAt terms (1 - x > 0 and 1 + x > 0 there). UCHypSC applies it at the rational bracket with fr_a, fr_b. -/
namespace UCHypSCr
open Real

noncomputable def f (r : ℝ) : ℝ := -(1 - r) * Real.log (1 - r) - r * Real.log (1 + r)

theorem f_contAt (x : ℝ) (h1 : 1 - x ≠ 0) (h2 : 1 + x ≠ 0) : ContinuousAt f x := by
  have c1 : ContinuousAt (fun r : ℝ => 1 - r) x := continuousAt_const.sub continuousAt_id
  have c2 : ContinuousAt (fun r : ℝ => 1 + r) x := continuousAt_const.add continuousAt_id
  have l1 : ContinuousAt (fun r : ℝ => Real.log (1 - r)) x := c1.log h1
  have l2 : ContinuousAt (fun r : ℝ => Real.log (1 + r)) x := c2.log h2
  have h : ContinuousAt (fun r : ℝ => -(1 - r) * Real.log (1 - r) - r * Real.log (1 + r)) x :=
    (c1.neg.mul l1).sub (continuousAt_id.mul l2)
  exact h

theorem root_of_signs (a b : ℝ) (hab : a ≤ b) (ha0 : 0 ≤ a) (hb1 : b < 1) (hfa : 0 < f a) (hfb : f b < 0) :
    ∃ r : ℝ, a ≤ r ∧ r ≤ b ∧ f r = 0 := by
  have hc : ContinuousOn f (Set.Icc a b) := by
    intro x hx
    have hx0 : a ≤ x := hx.1
    have hx1 : x ≤ b := hx.2
    have h1 : (0 : ℝ) < 1 - x := by linarith
    have h2 : (0 : ℝ) < 1 + x := by linarith
    exact (f_contAt x h1.ne' h2.ne').continuousWithinAt
  have h0 : (0 : ℝ) ∈ Set.Icc (f b) (f a) := ⟨hfb.le, hfa.le⟩
  obtain ⟨r, ⟨h1, h2⟩, h3⟩ := intermediate_value_Icc' hab hc h0
  exact ⟨r, h1, h2, h3⟩

end UCHypSCr

#print axioms UCHypSCr.root_of_signs
