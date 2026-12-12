import UCHypSC
import UCPW2_sc
set_option maxRecDepth 100000
/-! D2 step 40: Hyp SC discharged for the C2 certificate's own scalar record UCPW2.SC (c2/UCPW2_sc.lean). -/
namespace UCHypSC
theorem brOk_SC : brOk UCPW2.SC = true := by decide +kernel
theorem hypSC_SC : ∃ r : ℝ, 6909077387254067 / 10000000000000000 ≤ r ∧ r ≤ 863634673406761 / 1250000000000000 ∧ fr r = 0 ∧
    UCPW2.Hyp UCPW2.SC (qOf r) (Real.log 2) (δOf r) r ∧ 0 < qOf r ∧
    UCJ.phi (δOf r ^ 2) (Real.log 2) r = 1 ∧ -1 ≤ δOf r ∧ δOf r ≤ 1 ∧ δOf r ^ 2 ≤ 1 / 2 ∧
    qOf r * Real.log 2 = (1 - r) * Real.log (1 + r) := e369_hypSC UCPW2.SC brOk_SC
end UCHypSC
#print axioms UCHypSC.hypSC_SC
