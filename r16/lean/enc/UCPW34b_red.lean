import UCI8
import UCPW34

/-! UCPW34b_red (RED CONTROL: a ≥ 1/2 in place of 2/3; must fail) (D2 step 37, 12 Dec 2026; hand-written): checks C3/C4 (UCPW34.kl_c34) give PW(a) of UCI8 for every
a ∈ [2/3, 1), κ = 39/100, through UCI8.pw_of_KL; with R = Rr (F(r,·)/(qL)) the side condition C R ≥ 0 comes from N8 (d). -/

open Real

namespace UCPW34

theorem pw_c34 {C : ℝ} {R : ℝ → ℝ} (hCR : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → 0 ≤ C * R x)
    (a : ℝ) (ha : 1 / 2 ≤ a) (ha1 : a < 1) : UCI8.PW (39 / 100) C R a :=
  UCI8.pw_of_KL a hCR (fun x hx0 hx1 => kl_c34 a ha ha1 x hx0 hx1)

theorem pw_c34_Rr {C q L δ r : ℝ} (hC : 0 ≤ C) (hqL : 0 < q * L) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hφr : UCJ.phi (δ ^ 2) L r = 1)
    (hFb : ∀ x y : ℝ, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
      0 ≤ binEntropy (x * y) + q * L * UCJ.phi (δ ^ 2) L x * UCJ.phi (δ ^ 2) L y - y * binEntropy x - x * binEntropy y)
    (a : ℝ) (ha : 1 / 2 ≤ a) (ha1 : a < 1) : UCI8.PW (39 / 100) C (UCI8.Rr q L δ r) a :=
  pw_c34 (fun x hx0 hx1 => mul_nonneg hC (UCI8.Rr_nonneg hqL hr0 hr1 hφr hFb x hx0 hx1)) a ha ha1

end UCPW34
#print axioms UCPW34.pw_c34_Rr
