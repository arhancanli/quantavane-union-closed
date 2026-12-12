import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.LinearCombination

/-! Union-closed round 16, reduction pieces R2-R9 (hand-written, D2 step 21, 12 Dec 2026). Scalar (algebra / finite inequality)
layers of the reduction in the written proof (v7), Sections 2-7. Expectations of the
paper appear as real variables; the hypotheses are exactly the facts the paper integrates (named in each docstring).
Inverse atoms: ip = 1/p (p * ip = 1), k = 1/(p alpha) (k * (p * alpha) = 1), gamma * r = h_r, alpha * p = p - gamma. -/
namespace UCReductionRed

/-- R2 (Section 2 identities): c = r alpha, b_m = gamma (t0 + D), b_m m = (t0 + D) e_*,
with c = r - h_r/p, b_m = -h_r gamma/(p alpha), D = -h_r/(p alpha) - t0, t0 = r - m, e_* = gamma m. -/
theorem const_ids (r hr p ip γ α k m c bm D es : ℝ) (hpip : p * ip = 1) (hγr : γ * r = hr) (hαp : α * p = p - γ)
    (hc : c = r - hr * ip) (hbm : bm = -hr * γ * k) (hD : D = -hr * k - (r - m)) (hes : es = γ * m) :
    c = r * α ∧ bm = γ * ((r - m) + D) ∧ bm * m = ((r - m) + D) * es := by
  have h1 : α = 1 - γ * ip := by linear_combination (1 - α) * hpip + ip * hαp
  subst hc hbm hD hes
  exact ⟨by linear_combination (-r) * h1 + ip * hγr, by ring, by ring⟩

/-- R3 = Lemma 4.3 (signed): from the integrated third inequality of (I1), E[(X-r)h] - (h_r/p)(e - h_r t) >= -Rb, the
identity c t = s - e/p - bb and E[(X-m)h] = E[(X-r)h] + (r-m) e: E[(X-m)h] >= -D e + b_m s - b_m bb - Rb. -/
theorem signed (r hr p ip γ α k m c bm D E1 Em e t s bb Rb : ℝ) (hpip : p * ip = 1) (hγr : γ * r = hr)
    (hαp : α * p = p - γ) (hk : k * (p * α) = 1) (hc : c = r - hr * ip) (hbm : bm = -hr * γ * k)
    (hD : D = -hr * k - (r - m)) (hI1 : E1 - hr * ip * (e - hr * t) ≥ -Rb) (ht : c * t = s - e * ip - bb)
    (hEm : Em = E1 + (r - m) * e) :
    Em ≥ -D * e + bm * s - bm * bb - Rb := by
  have h1 : α = 1 - γ * ip := by linear_combination (1 - α) * hpip + ip * hαp
  have h2 : k * α = ip := by linear_combination (-k * α) * hpip + ip * hk
  have h3 : γ * k * c = hr * ip := by subst hc; linear_combination k * hγr - hr * k * h1 + hr * h2
  have key : hr * ip * (e - hr * t) + (r - m) * e = -D * e + bm * s - bm * bb := by
    subst hD hbm; linear_combination (-hr * γ * k) * ht + hr * t * h3 + hr * e * k * h1 - hr * e * h2
  linarith

/-- R4 = Lemma 4.2(a) as algebra: with EF = U + qL t^2 - 2se, E_K J = V - L E[t_Z^2] (UCRedLocal.ekj_eq) and
Var(t_Z) = E[t_Z^2] - t^2, g = U + qV - 2se equals EF + q E_K J + qL Var(t_Z). -/
theorem local_a (q L U V s e t Et2 : ℝ) :
    U + q * V - 2 * s * e = (U + q * L * t ^ 2 - 2 * s * e) + q * (V - L * Et2) + q * L * (Et2 - t ^ 2) := by ring

/-- R5 = Lemma 4.2(d): from (c) E_K J >= 2/5 E(t_Z b_Z) - 11/25 Rb and the covariance bound t B <= E(t_Z b_Z) + y sqrt B
(UCRedLocal.cov_cs, y = sqrt Var t_Z): q E_K J + qL y^2 >= q B (2t/5 - 1/(25L)) - 11q/25 Rb. -/
theorem local_d (q L t B Rb EKJ Etb y : ℝ) (hq : 0 ≤ q) (hL : 0 < L) (hB : 0 ≤ B)
    (hc : EKJ ≥ 2 / 5 * Etb - 11 / 25 * Rb) (hcov : t * B ≤ Etb + y * Real.sqrt B) :
    q * EKJ + q * L * y ^ 2 ≥ q * B * (t / 2 - 1 / (25 * L)) - 11 * q / 25 * Rb := by
  set sB := Real.sqrt B with hsBdef
  have hsB : sB ^ 2 = B := Real.sq_sqrt hB
  have key : q * L * y ^ 2 - 2 * q / 5 * y * sB + q * B / (25 * L) = q * L * (y - sB / (5 * L)) ^ 2 := by
    rw [← hsB]; field_simp; try ring
  have hsq : 0 ≤ q * L * (y - sB / (5 * L)) ^ 2 := mul_nonneg (mul_nonneg hq hL.le) (sq_nonneg _)
  have e1 : q * B * (2 * t / 5 - 1 / (25 * L)) = 2 * q / 5 * (t * B) - q * B / (25 * L) := by field_simp; try ring
  rw [e1]
  nlinarith [mul_le_mul_of_nonneg_left hc hq, mul_le_mul_of_nonneg_left hcov (by positivity : (0:ℝ) ≤ 2 * q / 5)]

/-- R3 = Lemma 4.3 (signed): from the integrated third inequality of (I1), E[(X-r)h] - (h_r/p)(e - h_r t) >= -Rb, the
identity c t = s - e/p - bb and E[(X-m)h] = E[(X-r)h] + (r-m) e: E[(X-m)h] >= -D e + b_m s - b_m bb - Rb. -/
theorem signed_red (r hr p ip γ α k m c bm D E1 Em e t s bb Rb : ℝ) (hpip : p * ip = 1) (hγr : γ * r = hr)
    (hαp : α * p = p - γ) (hk : k * (p * α) = 1) (hc : c = r - hr * ip) (hbm : bm = -hr * γ * k)
    (hD : D = -hr * k - (r - m)) (hI1 : E1 - hr * ip * (e - hr * t) ≥ -Rb) (ht : c * t = s - e * ip - bb)
    (hEm : Em = E1 + (r - m) * e) :
    Em ≥ D * e + bm * s - bm * bb - Rb := by
  have h1 : α = 1 - γ * ip := by linear_combination (1 - α) * hpip + ip * hαp
  have h2 : k * α = ip := by linear_combination (-k * α) * hpip + ip * hk
  have h3 : γ * k * c = hr * ip := by subst hc; linear_combination k * hγr - hr * k * h1 + hr * h2
  have key : hr * ip * (e - hr * t) + (r - m) * e = -D * e + bm * s - bm * bb := by
    subst hD hbm; linear_combination (-hr * γ * k) * ht + hr * t * h3 + hr * e * k * h1 - hr * e * h2
  linarith

end UCReductionRed
