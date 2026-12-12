import UCEncKR
import UCEncK3
import UCN8Data_e369

/-! Union-closed round 16, e369: THE CONSTANTS LAYER (hand-written, D2 step 20, 12 Dec 2026).
Every real constant the Lean-checked layers of the e369 certificate take as a hypothesis, written out as a formula in the
root r, lies in the rational enclosure that layer assumes: the box layer (KR.ok: K1, K2P, K2M, K3, K4, K5; UCBoxSound_e369,
UCBox_e369.n8d_real), the scalar layer (Gamma0 and m two-sided; UCScalar_e369.scalar_layer) and N8 (a)(b)(c)
(P = (A0+B')e*, M = (A0-B')e*, BM = b_m m, DE = d0 e*, QL = qL, m one-sided; UCN8_e369.n8_abc). -/
namespace UCEnc
open Real

noncomputable section
def esR (r : ℝ) : ℝ := hR r / r * mR r
def bmR (r : ℝ) : ℝ := -hR r * (hR r / r) / (pR r * alphaR r)
def Gamma0R (r : ℝ) : ℝ := etaR r * t0R r - 14 / 5 * (1 - astarR r)
def PR (r : ℝ) : ℝ := (WR r / 2 + BpR r) * esR r
def MR (r : ℝ) : ℝ := (WR r / 2 - BpR r) * esR r
def BMR (r : ℝ) : ℝ := bmR r * mR r
def DER (r : ℝ) : ℝ := d0R r * esR r
end

theorem eGam0_eval (r : ℝ) : eGam03.eval r = Gamma0R r := by
  simp only [eGam03, eEta3, eW3, eB03, eD03, eAstar3, eD3, eAlpha3, eP3, eQL3, eM3, eL23, eHr3, E.eval,
    Gamma0R, etaR, WR, b0R, d0R, astarR, DR, alphaR, pR, t0R, qLR, mR, hR]; push_cast [div_one]; ring_nf
theorem eMm_eval (r : ℝ) : eMm3.eval r = mR r := by
  simp only [eMm3, eM3, eL23, E.eval, mR]; push_cast [div_one]; ring_nf
set_option maxRecDepth 200000 in
theorem ePp_eval (r : ℝ) : ePp3.eval r = PR r := by
  simp only [ePp3, eEs3, eBp3, eEta3, eW3, eB03, eD03, eAstar3, eD3, eAlpha3, eP3, eQL3, eM3, eL23, eHr3, E.eval,
    PR, esR, BpR, etaR, WR, b0R, d0R, astarR, DR, alphaR, pR, t0R, qLR, mR, hR]; push_cast [div_one]; ring_nf
set_option maxRecDepth 200000 in
theorem eMn_eval (r : ℝ) : eMn3.eval r = MR r := by
  simp only [eMn3, eEs3, eBp3, eEta3, eW3, eB03, eD03, eAstar3, eD3, eAlpha3, eP3, eQL3, eM3, eL23, eHr3, E.eval,
    MR, esR, BpR, etaR, WR, b0R, d0R, astarR, DR, alphaR, pR, t0R, qLR, mR, hR]; push_cast [div_one]; ring_nf
theorem eBM_eval (r : ℝ) : eBM3.eval r = BMR r := by
  simp only [eBM3, eAlpha3, eP3, eM3, eL23, eHr3, E.eval, BMR, bmR, alphaR, pR, mR, hR]; push_cast [div_one]; ring_nf
theorem eDE_eval (r : ℝ) : eDE3.eval r = DER r := by
  simp only [eDE3, eEs3, eD03, eAstar3, eP3, eQL3, eM3, eL23, eHr3, E.eval, DER, esR, d0R, astarR, pR, qLR, mR, hR]
  push_cast [div_one]; ring_nf
theorem eQLc_eval (r : ℝ) : eQLc3.eval r = qLR r := by
  simp only [eQLc3, eQL3, eM3, eL23, E.eval, qLR, mR]; push_cast [div_one]; ring_nf

theorem PLO_eq : PpL = UCN8e369.PLO := by decide +kernel
theorem MHI_eq : MnH = UCN8e369.MHI := by decide +kernel
theorem BMHI_eq : BMH = UCN8e369.BMHI := by decide +kernel
theorem DELO_eq : DEL = UCN8e369.DELO := by decide +kernel
theorem QLLO_eq : QLcL = UCN8e369.QLLO := by decide +kernel
theorem MLO_chk : chk 224 216 XR eMm3 UCN8e369.MLO 1000 = true := by decide +kernel

/-- the scalar-layer ends, as the real literals of UCScalar_e369.scalar_layer -/
theorem scalar_ends :
    ((Gam0L : ℚ) : ℝ) = (16209166560315517352919515486198349/500000000000000000000000000000000000 : ℝ) ∧
    ((Gam0H : ℚ) : ℝ) = (16209166560315517352919515487198349/500000000000000000000000000000000000 : ℝ) ∧
    ((MmL : ℚ) : ℝ) = (3085573700166011017208977223980451/5000000000000000000000000000000000 : ℝ) ∧
    ((MmH : ℚ) : ℝ) = (3085573700166011017208977223990451/5000000000000000000000000000000000 : ℝ) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [Gam0L, Gam0H, MmL, MmH] <;> push_cast <;> ring

/-- THE CONSTANTS LAYER: for every root r of froot in [RL, RH], every constant hypothesis of the box layer, the scalar layer
and N8 (a)(b)(c) holds for the paper's formulas at r. -/
theorem constants_root (r : ℝ) (h1 : ((RL : ℚ) : ℝ) ≤ r) (h2 : r ≤ ((RH : ℚ) : ℝ)) (hr : froot r = 0) :
    (KRroot r).ok ∧
    (((Gam0L : ℚ) : ℝ) ≤ Gamma0R r ∧ Gamma0R r ≤ ((Gam0H : ℚ) : ℝ)) ∧ (((MmL : ℚ) : ℝ) ≤ mR r ∧ mR r ≤ ((MmH : ℚ) : ℝ)) ∧
    ((UCN8e369.PLO : ℚ) : ℝ) ≤ PR r ∧ MR r ≤ ((UCN8e369.MHI : ℚ) : ℝ) ∧ BMR r ≤ ((UCN8e369.BMHI : ℚ) : ℝ) ∧
    ((UCN8e369.DELO : ℚ) : ℝ) ≤ DER r ∧ ((UCN8e369.QLLO : ℚ) : ℝ) ≤ qLR r ∧ ((UCN8e369.MLO : ℚ) : ℝ) ≤ mR r := by
  obtain ⟨a, b⟩ := root_in_RL2_RH2 r h1 h2 hr
  have hx : XR.mem r := And.intro a b
  have g := chk_sound _ _ _ _ _ _ Gam0_chk r hx
  have m := chk_sound _ _ _ _ _ _ Mm_chk r hx
  have pp := chk_sound _ _ _ _ _ _ Pp_chk r hx
  have mn := chk_sound _ _ _ _ _ _ Mn_chk r hx
  have bm := chk_sound _ _ _ _ _ _ BM_chk r hx
  have de := chk_sound _ _ _ _ _ _ DE_chk r hx
  have ql := chk_sound _ _ _ _ _ _ QLc_chk r hx
  rw [eGam0_eval] at g
  rw [eMm_eval] at m
  rw [ePp_eval] at pp
  rw [eMn_eval] at mn
  rw [eBM_eval] at bm
  rw [eDE_eval] at de
  rw [eQLc_eval] at ql
  have ml := chk_sound _ _ _ _ _ _ MLO_chk r hx
  rw [eMm_eval] at ml
  rw [← PLO_eq, ← MHI_eq, ← BMHI_eq, ← DELO_eq, ← QLLO_eq]
  exact ⟨KR_root r h1 h2 hr, g, m, pp.1, mn.2, bm.2, de.1, ql.1, ml.1⟩

end UCEnc

#print axioms UCEnc.constants_root
