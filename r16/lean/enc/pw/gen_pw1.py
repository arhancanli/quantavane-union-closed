# D2 step 38: generator + Program A for check C1 (App. A.7) -> UCPW1.lean (+ red control UCPW1_red.lean).
# Claim certified: k(x) = 2x(1-x)(log(1-x) - log x) - x <= 23/75 on [1/64, 1/2] (box chain); the rest of C1 is the
# analytic Lean head (pw/UCPW1_head.lean). Program A: exact Fraction re-check of every box condition + mpmath 50-digit
# check of every log enclosure claim + an independent dense float check of k and of the C1 conclusion f >= 0.
# Program B: the Lean kernel (UCPW1.k_ok by decide +kernel; logs recomputed by UCEnc.logPt, Taylor n=32).
import os
from fractions import Fraction as F
import mpmath as mp
mp.mp.dps = 50
D = os.path.dirname(os.path.abspath(__file__)); ENC = os.path.dirname(D)
NT = 32; PAD = mp.mpf('2e-9'); S = 2**40; KB = F(23, 75); X0 = F(1, 64)
def lg(p): return mp.log(mp.mpf(p.numerator) / p.denominator)
def up(v): return F(int(mp.ceil((v + PAD) * S)), S)
def dn(v): return F(int(mp.floor((v - PAD) * S)), S)
def boxQ(x0, x1, la, lb, kb=KB): return 0 < x0 <= x1 <= F(1, 2) and 2 * x1 * (1 - x1) * (la - lb) - x0 <= kb
boxes = []; x0 = X0; st = F(1, 2**12)
while x0 < F(1, 2):
    x1 = min(x0 + st, F(1, 2)); la, lb = up(lg(1 - x0)), dn(lg(x0))
    if boxQ(x0, x1, la, lb):
        boxes.append((x1, la, lb)); x0 = x1; st = min(st * 2, F(1, 16))
    else:
        st /= 2; assert st > F(1, 2**30)
# Program A
bad = 0; x0 = X0; mm = 1
for (x1, la, lb) in boxes:
    bad += not (boxQ(x0, x1, la, lb) and lg(1 - x0) <= mp.mpf(la.numerator) / la.denominator and mp.mpf(lb.numerator) / lb.denominator <= lg(x0))
    mm = min(mm, KB - (2 * x1 * (1 - x1) * (la - lb) - x0)); x0 = x1
bad += not (x0 >= F(1, 2))
# small-x analytic bound at x = 1/64 and dense float checks (sanity, not part of the proof)
small = 2 * (1 / 64) * (3 * 0.6931471808 - 1) + 0.25 - 1 / 64
kmax = max(float(2 * t * (1 - t) * (mp.log(1 - t) - mp.log(t)) - t) for t in (mp.mpf(i) / 20000 for i in range(1, 20000)))
import numpy as np
def h(x): x = np.clip(x, 1e-300, 1 - 1e-16); return -x * np.log(x) - (1 - x) * np.log(1 - x)
xs = np.linspace(0, 1, 100001); fmin = 1
for a in np.linspace(1e-6, 1 / 12, 400):
    f = 0.39 * (h(a) + np.log((1 - a) / a) * (xs - a) - h(xs)) - (xs - a) * (h(xs) - h(a)); fmin = min(fmin, f.min())
print(f"PROGRAM_A boxes={len(boxes)} bad={bad} min_margin={float(mm):.3e} small_bound={small:.4f}<=0.3067 kmax_grid={kmax:.5f} fmin_grid={fmin:.2e}")
def q(v): return f"({v.numerator}/{v.denominator} : ℚ)"
cert = "def kcert : List (ℚ × ℚ × ℚ) := [\n" + ",\n".join(f"  ({q(x)}, {q(a)}, {q(b)})" for x, a, b in boxes) + "]\n"
tail = f"""
theorem k_ok : kok {NT} (1 / 64) kcert = true := by decide +kernel

theorem kx_bound (x : ℝ) (h0 : 0 < x) (h1 : x < 1) : kfun x ≤ 23 / 75 := by
  rcases le_total x (1 / 64) with hs | hs
  · exact k_small h0 hs
  rcases le_total x (1 / 2) with hm | hm
  · exact kok_sound {NT} kcert (1 / 64) k_ok x (by push_cast; linarith) hm
  · exact k_large hm h1

lemma F1_mono {{a : ℝ}} (ha : a ≤ 1 / 12) : MonotoneOn (F1 a) (Ioo 0 1) := by
  apply monotoneOn_of_deriv_nonneg (convex_Ioo 0 1)
  · exact fun x hx => (hasDerivAt_F1 a hx.1 hx.2).continuousAt.continuousWithinAt
  · rw [interior_Ioo]; exact fun x hx => (hasDerivAt_F1 a hx.1 hx.2).differentiableAt.differentiableWithinAt
  · rw [interior_Ioo]; intro x hx
    rw [(hasDerivAt_F1 a hx.1 hx.2).deriv]
    exact F1_deriv_nonneg ha hx.1 hx.2 (kx_bound x hx.1 hx.2)

/-- check C1 of App. A.7: the KL form of PW(a) for every a ∈ (0, 1/12] and x ∈ [0, 1] -/
theorem kl_c1 (a : ℝ) (ha0 : 0 < a) (ha : a ≤ 1 / 12) (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : G a x := by
  have ha1 : a < 1 := by linarith
  have hl : Real.log ((1 - a) / a) = hd a := by unfold hd; exact Real.log_div (sub_pos.2 ha1).ne' ha0.ne'
  have hFa : F1 a a = 0 := by unfold F1; rw [hl]; ring
  have hfa : fC1 a a = 0 := by unfold fC1; ring
  have hmono := F1_mono ha
  have aI : a ∈ Ioo (0 : ℝ) 1 := ⟨ha0, ha1⟩
  have hcont : Continuous (fun y => fC1 a y) := by simp only [fC1]; fun_prop
  have key : 0 ≤ fC1 a x := by
    rcases le_total x a with hxa | hxa
    · have hA : AntitoneOn (fC1 a) (Icc 0 a) := by
        apply antitoneOn_of_deriv_nonpos (convex_Icc 0 a) hcont.continuousOn
        · rw [interior_Icc]
          exact fun y hy => (hasDerivAt_fC1 a hy.1 (by linarith [hy.2])).differentiableAt.differentiableWithinAt
        · rw [interior_Icc]; intro y hy
          rw [(hasDerivAt_fC1 a hy.1 (by linarith [hy.2])).deriv]
          have := hmono ⟨hy.1, by linarith [hy.2]⟩ aI hy.2.le
          linarith
      have := hA ⟨hx0, hxa⟩ ⟨ha0.le, le_rfl⟩ hxa
      linarith
    · have hM : MonotoneOn (fC1 a) (Icc a 1) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc a 1) hcont.continuousOn
        · rw [interior_Icc]
          exact fun y hy => (hasDerivAt_fC1 a (by linarith [hy.1]) hy.2).differentiableAt.differentiableWithinAt
        · rw [interior_Icc]; intro y hy
          rw [(hasDerivAt_fC1 a (by linarith [hy.1]) hy.2).deriv]
          have := hmono aI ⟨by linarith [hy.1], hy.2⟩ hy.1.le
          linarith
      have := hM ⟨le_rfl, ha1.le⟩ ⟨hxa, hx1⟩ hxa
      linarith
  unfold G; unfold fC1 at key; linarith

theorem pw_c1 {{C : ℝ}} {{R : ℝ → ℝ}} (hCR : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → 0 ≤ C * R x)
    (a : ℝ) (ha0 : 0 < a) (ha : a ≤ 1 / 12) : UCI8.PW (39 / 100) C R a :=
  UCI8.pw_of_KL a hCR (fun x hx0 hx1 => kl_c1 a ha0 ha x hx0 hx1)

/-- PW(a) for a ∈ (0, 1/12] ∪ [2/3, 1) with R = F(r,·)/(qL): checks C1, C3, C4 (C2 for a ∈ (1/12, 2/3) still open) -/
theorem pw_c134_Rr {{C q L δ r : ℝ}} (hC : 0 ≤ C) (hqL : 0 < q * L) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hφr : UCJ.phi (δ ^ 2) L r = 1)
    (hFb : ∀ x y : ℝ, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
      0 ≤ binEntropy (x * y) + q * L * UCJ.phi (δ ^ 2) L x * UCJ.phi (δ ^ 2) L y - y * binEntropy x - x * binEntropy y)
    (a : ℝ) (ha0 : 0 < a) (ha1 : a < 1) (ha : a ≤ 1 / 12 ∨ 2 / 3 ≤ a) : UCI8.PW (39 / 100) C (UCI8.Rr q L δ r) a := by
  have hCR : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → 0 ≤ C * UCI8.Rr q L δ r x :=
    fun x hx0 hx1 => mul_nonneg hC (UCI8.Rr_nonneg hqL hr0 hr1 hφr hFb x hx0 hx1)
  rcases ha with h | h
  · exact pw_c1 hCR a ha0 h
  · exact UCPW34.pw_c34 hCR a h ha1

end UCPW1
#print axioms UCPW1.pw_c134_Rr
"""
head = open(os.path.join(D, "UCPW1_head.lean")).read()
for name, red in (("UCPW1", False), ("UCPW1_red", True)):
    body = head + "\n" + cert + tail
    if red:  # RED: the k bound 23/75 replaced by 3/10 everywhere (FALSE: max k = 0.30082 > 3/10); everything else identical
        body = body.replace("23 / 75", "3 / 10").replace("/-! UCPW1 (", "/-! UCPW1_red (RED CONTROL: k bound 3/10 < max k = 0.30082, k_ok must fail; k_false shows the kernel evaluates the check to false) (")
        body = body.replace("theorem k_ok :", "theorem k_false : kok 32 (1 / 64) kcert = false := by decide +kernel\n\ntheorem k_ok :")
    open(os.path.join(ENC, name + ".lean"), "w").write(body)
print("wrote", os.path.join(ENC, "UCPW1.lean"), os.path.getsize(os.path.join(ENC, "UCPW1.lean")), "bytes")
