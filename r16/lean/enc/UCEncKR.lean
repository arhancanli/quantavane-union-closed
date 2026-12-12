import UCEncK2
import UCBoxSound_e369

/-! Union-closed round 16, e369: the constants layer E4 (hand-written, D2 step 20, 12 Dec 2026).
The six box-layer constants K1, K2P, K2M, K3, K4, K5, written out as real formulas in the root r (natural log, C_cov = 13/25,
kappa = 39/100, a0 = 9/50, mu = 14/5, theta = 23; certA_r16.py lines 57-73, gen_lean_box.py line 43), lie in Program A's
rational enclosures: for every root r of froot in [RL, RH], `(KRroot r).ok`, the hypothesis `K.ok` of UCBoxSound_e369 /
UCBox_e369.n8d_real. Proof: kernel checks of UCEncK (K1, K3, K4, K5) and UCEncK2 (K2P, K2M, with exp), each E-term equal to
the formula below by simp + ring, and the rational ends equal to UCBoxCore_e369's by decide. -/
namespace UCEnc
open Real

noncomputable section
def mR (r : ℝ) : ℝ := 1 / 2 + (1 - r) * Real.log (1 + r) / (2 * Real.log 2)
def qLR (r : ℝ) : ℝ := (2 * mR r - 1) * Real.log 2
def hR (r : ℝ) : ℝ := -(r * Real.log r) - (1 - r) * Real.log (1 - r)
def pR (r : ℝ) : ℝ := Real.log ((1 - r) / r)
def alphaR (r : ℝ) : ℝ := 1 - hR r / r / pR r
def t0R (r : ℝ) : ℝ := r - mR r
def DR (r : ℝ) : ℝ := -hR r / (pR r * alphaR r) - t0R r
def astarR (r : ℝ) : ℝ := mR r * (-(r * r * Real.log (r * r)) - (1 - r * r) * Real.log (1 - r * r)) / (r * hR r)
def d0R (r : ℝ) : ℝ := 2 * mR r - astarR r + 2 * qLR r * (mR r / r) / (pR r * (r - hR r / pR r))
def b0R (r : ℝ) : ℝ := Real.exp ((1 - DR r / (39 / 100)) * Real.log (9 / 50))
def WR (r : ℝ) : ℝ := (39 / 100 - DR r) / (1 - b0R r)
def etaR (r : ℝ) : ℝ := (39 / 100 - DR r) / DR r * (b0R r - 9 / 50) / (1 - b0R r)
def BpR (r : ℝ) : ℝ := etaR r * (t0R r + DR r) + WR r * (9 / 50 - 1 / 2) - 14 / 5 * d0R r
def K1R (r : ℝ) : ℝ := 13 / 25 * hR r / qLR r
def K2PR (r : ℝ) : ℝ := -(WR r / 2 + BpR r) - 14 / 5 * (astarR r + d0R r) - 2 * 23 * mR r
def K2MR (r : ℝ) : ℝ := (WR r / 2 - BpR r) - 14 / 5 * (astarR r + d0R r) - 2 * 23 * mR r
def K3R (r : ℝ) : ℝ := -mR r + DR r + 13 / 25 * r / qLR r
def K4R (r : ℝ) : ℝ := qLR r
def K5R (r : ℝ) : ℝ := -(13 / 25) / qLR r
/-- the paper's constants at r, packaged for the box layer -/
def KRroot (r : ℝ) : UCBoxe369.KR := ⟨K1R r, K2PR r, K2MR r, K3R r, K4R r, K5R r⟩
end

theorem eK1_eval (r : ℝ) : eK1.eval r = K1R r := by
  simp only [eK1, eQL, eM, eL2, eHr, E.eval, K1R, qLR, mR, hR]; push_cast [div_one]; ring_nf
theorem eK3_eval (r : ℝ) : eK3.eval r = K3R r := by
  simp only [eK3, eD, eAlpha, eP, eQL, eM, eL2, eHr, E.eval, K3R, DR, alphaR, pR, t0R, qLR, mR, hR]; push_cast [div_one]; ring_nf
theorem eK4_eval (r : ℝ) : eK4.eval r = K4R r := by
  simp only [eK4, eQL, eM, eL2, E.eval, K4R, qLR, mR]; push_cast [div_one]; ring_nf
theorem eK5_eval (r : ℝ) : eK5.eval r = K5R r := by
  simp only [eK5, eQL, eM, eL2, E.eval, K5R, qLR, mR]; push_cast [div_one]; ring_nf
theorem eK2P_eval (r : ℝ) : eK2P'.eval r = K2PR r := by
  simp only [eK2P', eBp', eEta', eW', eB0', eD0', eAstar', eD', eAlpha', eP', eQL', eM', eL2', eHr', E.eval,
    K2PR, BpR, etaR, WR, b0R, d0R, astarR, DR, alphaR, pR, t0R, qLR, mR, hR]; push_cast [div_one]; ring_nf
theorem eK2M_eval (r : ℝ) : eK2M'.eval r = K2MR r := by
  simp only [eK2M', eBp', eEta', eW', eB0', eD0', eAstar', eD', eAlpha', eP', eQL', eM', eL2', eHr', E.eval,
    K2MR, BpR, etaR, WR, b0R, d0R, astarR, DR, alphaR, pR, t0R, qLR, mR, hR]; push_cast [div_one]; ring_nf

theorem K1L_eq : K1L = UCBoxe369.K1L := by decide +kernel
theorem K1H_eq : K1H = UCBoxe369.K1H := by decide +kernel
theorem K2PL_eq : K2PL = UCBoxe369.K2PL := by decide +kernel
theorem K2PH_eq : K2PH = UCBoxe369.K2PH := by decide +kernel
theorem K2ML_eq : K2ML = UCBoxe369.K2ML := by decide +kernel
theorem K2MH_eq : K2MH = UCBoxe369.K2MH := by decide +kernel
theorem K3L_eq : K3L = UCBoxe369.K3L := by decide +kernel
theorem K3H_eq : K3H = UCBoxe369.K3H := by decide +kernel
theorem K4L_eq : K4L = UCBoxe369.K4L := by decide +kernel
theorem K4H_eq : K4H = UCBoxe369.K4H := by decide +kernel
theorem K5L_eq : K5L = UCBoxe369.K5L := by decide +kernel
theorem K5H_eq : K5H = UCBoxe369.K5H := by decide +kernel

/-- THE CONSTANTS LAYER: for every root r of froot in [RL, RH], the paper's six box constants at r satisfy KR.ok -/
theorem KR_root (r : ℝ) (h1 : ((RL : ℚ) : ℝ) ≤ r) (h2 : r ≤ ((RH : ℚ) : ℝ)) (hr : froot r = 0) : (KRroot r).ok := by
  obtain ⟨⟨a1, a2⟩, ⟨a3, a4⟩, ⟨a5, a6⟩, ⟨a7, a8⟩⟩ := K1345_root r h1 h2 hr
  obtain ⟨⟨b1, b2⟩, ⟨b3, b4⟩⟩ := K2_root r h1 h2 hr
  rw [eK1_eval] at a1 a2
  rw [eK3_eval] at a3 a4
  rw [eK4_eval] at a5 a6
  rw [eK5_eval] at a7 a8
  rw [eK2P_eval] at b1 b2
  rw [eK2M_eval] at b3 b4
  unfold UCBoxe369.KR.ok KRroot
  rw [← K1L_eq, ← K1H_eq, ← K2PL_eq, ← K2PH_eq, ← K2ML_eq, ← K2MH_eq, ← K3L_eq, ← K3H_eq, ← K4L_eq, ← K4H_eq,
    ← K5L_eq, ← K5H_eq]
  exact ⟨a1, a2, b1, b2, b3, b4, a3, a4, a5, a6, a7, a8⟩

end UCEnc

#print axioms UCEnc.KR_root
