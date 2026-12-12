import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.LinearCombination

/-! Union-closed round 16, reduction pieces R2-R9 (hand-written, D2 step 21, 12 Dec 2026). Scalar (algebra / finite inequality)
layers of the reduction in the written proof (v7), Sections 2-7. Expectations of the
paper appear as real variables; the hypotheses are exactly the facts the paper integrates (named in each docstring).
Inverse atoms: ip = 1/p (p * ip = 1), k = 1/(p alpha) (k * (p * alpha) = 1), gamma * r = h_r, alpha * p = p - gamma. -/
namespace UCReduction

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
    q * EKJ + q * L * y ^ 2 ≥ q * B * (2 * t / 5 - 1 / (25 * L)) - 11 * q / 25 * Rb := by
  set sB := Real.sqrt B with hsBdef
  have hsB : sB ^ 2 = B := Real.sq_sqrt hB
  have key : q * L * y ^ 2 - 2 * q / 5 * y * sB + q * B / (25 * L) = q * L * (y - sB / (5 * L)) ^ 2 := by
    rw [← hsB]; field_simp; try ring
  have hsq : 0 ≤ q * L * (y - sB / (5 * L)) ^ 2 := mul_nonneg (mul_nonneg hq hL.le) (sq_nonneg _)
  have e1 : q * B * (2 * t / 5 - 1 / (25 * L)) = 2 * q / 5 * (t * B) - q * B / (25 * L) := by field_simp; try ring
  rw [e1]
  nlinarith [mul_le_mul_of_nonneg_left hc hq, mul_le_mul_of_nonneg_left hcov (by positivity : (0:ℝ) ≤ 2 * q / 5)]

/-- R6 = Lemma 4.2(e): with q > 5/22, 0 <= t <= 1, E_K J >= 0, EF >= 2 kappa_F t Rb = t Rb/10, (c) and the covariance
bound: g = EF + q E_K J + qL y^2 >= t^2 B / D_b, D_b = 11/(1 - 1/(44 q L)). -/
theorem local_e (q L t B Rb EKJ Etb y EF g : ℝ) (hq : 5 / 22 < q) (hL : 0 < L) (hB : 0 ≤ B) (ht0 : 0 ≤ t)
    (ht1 : t ≤ 1) (hJ : 0 ≤ EKJ) (hEF : EF ≥ t * Rb / 10) (hc : EKJ ≥ 2 / 5 * Etb - 11 / 25 * Rb)
    (hcov : t * B ≤ Etb + y * Real.sqrt B) (hg : g = EF + q * EKJ + q * L * y ^ 2) :
    g ≥ t ^ 2 * B / (11 / (1 - 1 / (44 * q * L))) := by
  set sB := Real.sqrt B with hsBdef
  have hsB : sB ^ 2 = B := Real.sq_sqrt hB
  have hqL : 0 < q * L := mul_pos (by linarith) hL
  rw [div_div_eq_mul_div]
  have key : q * L * y ^ 2 - t * sB * y / 11 + t ^ 2 * B / (484 * (q * L)) = q * L * (y - t * sB / (22 * (q * L))) ^ 2 := by
    rw [← hsB]; field_simp; ring
  have hsq : 0 ≤ q * L * (y - t * sB / (22 * (q * L))) ^ 2 := mul_nonneg hqL.le (sq_nonneg _)
  have e1 : t ^ 2 * B * (1 - 1 / (44 * q * L)) / 11 = t ^ 2 * B / 11 - t ^ 2 * B / (484 * (q * L)) := by field_simp; try ring
  rw [e1]
  have s1 : q * EKJ ≥ 5 * t / 22 * EKJ := mul_le_mul_of_nonneg_right (by linarith) hJ
  have s2 : 5 * t / 22 * EKJ ≥ 5 * t / 22 * (2 / 5 * Etb - 11 / 25 * Rb) :=
    mul_le_mul_of_nonneg_left hc (by positivity)
  have s3 : t / 11 * (t * B) ≤ t / 11 * (Etb + y * sB) := mul_le_mul_of_nonneg_left hcov (by positivity)
  nlinarith [s1, s2, s3, hsq, key]

/-- R7 = Lemma 7.3 (LP): with C Rb - sigma' = E zeta + b_m m, U = EF - qL t^2 + 2se, g = EF + J_p, J_p >= 0 and
EF >= t D_m (Lemma 7.2(iv)): l_G - theta beta <= N(X). Here qL is the product q L. -/
theorem lp_bound (A0 B' C Rb σ' Ez bm m μU θ ε as d0 e es U g s t qL EF Jp Dm : ℝ) (hζ : C * Rb - σ' = Ez + bm * m)
    (hU : U = EF - qL * t ^ 2 + 2 * s * e) (hg : g = EF + Jp) (hJp : 0 ≤ Jp) (hEF : EF ≥ t * Dm) (hμθ : 0 ≤ μU + θ)
    (hθ : 0 ≤ θ) :
    (A0 + B') * max (e - es) 0 + (A0 - B') * max (-(e - es)) 0 + max (C * Rb - σ') 0
        + μU * (as * e + d0 * (e - es) - U) - θ * (g + 2 * (s - m + ε) * e)
      ≤ (A0 + B') * max (e - es) 0 + (A0 - B') * max (-(e - es)) 0 + max (Ez + bm * m) 0 + μU * (as * e + d0 * (e - es))
        + μU * qL * t ^ 2 - 2 * (μU + θ) * s * e + 2 * θ * (m - ε) * e - (μU + θ) * t * Dm := by
  rw [hζ, hU, hg]
  nlinarith [mul_le_mul_of_nonneg_left hEF hμθ, mul_nonneg hθ hJp]

/-- R8a: branch facts. Sign of x = e - e_*: -/
theorem branch_xpos (A0 B' e es : ℝ) (hx : 0 ≤ e - es) :
    (A0 + B') * max (e - es) 0 + (A0 - B') * max (-(e - es)) 0 = (A0 + B') * e + (-(A0 + B') * es) := by
  rw [max_eq_left hx, max_eq_right (by linarith)]; ring
theorem branch_xneg (A0 B' e es : ℝ) (hx : e - es ≤ 0) :
    (A0 + B') * max (e - es) 0 + (A0 - B') * max (-(e - es)) 0 = (-(A0 - B')) * e + (A0 - B') * es := by
  rw [max_eq_right hx, max_eq_left (by linarith)]; ring
/-- bracket active (b = 1) or not (b = 0) -/
theorem bracket_on (w : ℝ) (hw : 0 ≤ w) : max w 0 ≤ 1 * w := by rw [max_eq_left hw]; ring_nf; rfl
theorem bracket_off (w : ℝ) (hw : w ≤ 0) : max w 0 ≤ 0 * w := by rw [max_eq_right hw]; ring_nf; rfl
/-- sign d of D_m: t_* = t_lo if D_m >= 0, t_hi if D_m <= 0 -/
theorem dm_pos (t tlo Dm : ℝ) (ht : tlo ≤ t) (hD : 0 ≤ Dm) : t * Dm ≥ tlo * Dm := mul_le_mul_of_nonneg_right ht hD
theorem dm_neg (t thi Dm : ℝ) (ht : t ≤ thi) (hD : Dm ≤ 0) : t * Dm ≥ thi * Dm := mul_le_mul_of_nonpos_right ht hD

/-- R8b (box/branch bound, Section 7): in a box [slo,shi] x [tlo,thi] with e >= z, in the branch (ls, ks, bb, ts):
N(X) - Psi e <= K0 + E psi(X), where E psi = c_h e + bb E zeta + muU qL (tlo+thi) t - 2(muU+theta) z s - (muU+theta) t_* D_m. -/
theorem branch_bound (A0 B' Ez bm m μU θ ε as d0 e es s t qL Dm Ψ slo tlo thi z ls ks bb ts : ℝ)
    (hl : (A0 + B') * max (e - es) 0 + (A0 - B') * max (-(e - es)) 0 ≤ ls * e + ks)
    (hb : max (Ez + bm * m) 0 ≤ bb * (Ez + bm * m)) (hd : t * Dm ≥ ts * Dm)
    (hs : slo ≤ s) (he : z ≤ e) (htlo : tlo ≤ t) (hthi : t ≤ thi) (hμ : 0 ≤ μU) (hqL : 0 ≤ qL) (hμθ : 0 ≤ μU + θ) :
    (A0 + B') * max (e - es) 0 + (A0 - B') * max (-(e - es)) 0 + max (Ez + bm * m) 0 + μU * (as * e + d0 * (e - es))
        + μU * qL * t ^ 2 - 2 * (μU + θ) * s * e + 2 * θ * (m - ε) * e - (μU + θ) * t * Dm - Ψ * e
      ≤ (ks + bb * bm * m - μU * d0 * es - μU * qL * tlo * thi + 2 * (μU + θ) * z * slo)
        + ((ls + μU * (as + d0) - 2 * (μU + θ) * slo + 2 * θ * (m - ε) - Ψ) * e + bb * Ez
          + μU * qL * (tlo + thi) * t - 2 * (μU + θ) * z * s - (μU + θ) * ts * Dm) := by
  have h1 : 0 ≤ (μU + θ) * ((s - slo) * (e - z)) := mul_nonneg hμθ (mul_nonneg (by linarith) (by linarith))
  have h2 : 0 ≤ μU * qL * ((t - tlo) * (thi - t)) := mul_nonneg (mul_nonneg hμ hqL) (mul_nonneg (by linarith) (by linarith))
  have h3 : 0 ≤ (μU + θ) * (t * Dm - ts * Dm) := mul_nonneg hμθ (by linarith)
  nlinarith [h1, h2, h3, hl, hb]

/-- R8c (dual certificate to box corners): E Phi >= 0 gives E psi <= y0 + (y1-y2)s + (y3-y4)t - y5 e - y6 d D_m
(UCRedLocal.cert_expect); with y1..y6 >= 0, the box and d D_m >= 0 this is at most the corner value. -/
theorem cert_corner (y0 y1 y2 y3 y4 y5 y6 d Dm s t e slo shi tlo thi z Epsi : ℝ)
    (hE : Epsi ≤ y0 + (y1 - y2) * s + (y3 - y4) * t - y5 * e - y6 * d * Dm)
    (h1 : 0 ≤ y1) (h2 : 0 ≤ y2) (h3 : 0 ≤ y3) (h4 : 0 ≤ y4) (h5 : 0 ≤ y5) (h6 : 0 ≤ y6) (hdD : 0 ≤ d * Dm)
    (hs1 : slo ≤ s) (hs2 : s ≤ shi) (ht1 : tlo ≤ t) (ht2 : t ≤ thi) (he : z ≤ e) :
    Epsi ≤ y0 + y1 * shi - y2 * slo + y3 * thi - y4 * tlo - y5 * z := by
  nlinarith [mul_nonneg h1 (sub_nonneg.2 hs2), mul_nonneg h2 (sub_nonneg.2 hs1), mul_nonneg h3 (sub_nonneg.2 ht2),
    mul_nonneg h4 (sub_nonneg.2 ht1), mul_nonneg h5 (sub_nonneg.2 he), mul_nonneg h6 hdD]

/-- R8d ((N8) closes a branch): N - Psi e <= K0 + E psi, E psi <= corner, K0 + corner <= 0  =>  N - Psi e <= 0. -/
theorem n8_branch (NmPsi K0 Epsi corner : ℝ) (h1 : NmPsi ≤ K0 + Epsi) (h2 : Epsi ≤ corner) (h3 : K0 + corner ≤ 0) :
    NmPsi ≤ 0 := by linarith

/-- R9a = Lemma 7.1 step: g_lo >= 4/25 ((sqrt L t - 7/5 e)_+)^2 gives L t^2 <= 98/25 e^2 + 25/2 g_lo. -/
theorem lemT_Lt2 (L t e glo : ℝ) (hL : 0 ≤ L) (ht : 0 ≤ t) (he : 0 ≤ e)
    (hg : glo ≥ 4 / 25 * (max (Real.sqrt L * t - 7 / 5 * e) 0) ^ 2) :
    L * t ^ 2 ≤ 98 / 25 * e ^ 2 + 25 / 2 * glo := by
  have hu : (Real.sqrt L * t) ^ 2 = L * t ^ 2 := by rw [mul_pow, Real.sq_sqrt hL]
  have hu0 : 0 ≤ Real.sqrt L * t := mul_nonneg (Real.sqrt_nonneg _) ht
  rw [← hu]
  rcases le_total (Real.sqrt L * t - 7 / 5 * e) 0 with h | h
  · rw [max_eq_right h] at hg; nlinarith
  · rw [max_eq_left h] at hg; nlinarith [sq_nonneg (7 / 5 * e - (Real.sqrt L * t - 7 / 5 * e))]

/-- R9b = (N4) for e <= e1, first display: with s = m - eps + ds, sigma_lo^2 >= 0, U0 >= 2se - qL t^2 and R9a:
Lambda_T - Psi e <= e[-P_m - 2(muU+theta) ds + 98/25 muU q e] + g_lo[25/2 muU q - theta]. -/
theorem n4_small (Γ0 m μU θ ε Ψ q L e t s ds σ2 U0 glo : ℝ) (hs : s = m - ε + ds) (hσ : 0 ≤ σ2)
    (hU0 : U0 ≥ 2 * s * e - q * L * t ^ 2) (hLt : L * t ^ 2 ≤ 98 / 25 * e ^ 2 + 25 / 2 * glo) (hμ : 0 ≤ μU) (hq : 0 ≤ q) :
    (Γ0 + m + μU) * e - σ2 - μU * U0 - θ * (glo + 2 * (s - m + ε) * e) - Ψ * e
      ≤ e * (-(μU * (2 * (m - ε) - 1) - m - Γ0 + Ψ) - 2 * (μU + θ) * ds + 98 / 25 * μU * q * e)
        + glo * (25 / 2 * μU * q - θ) := by
  subst hs
  nlinarith [mul_le_mul_of_nonneg_left hU0 hμ, mul_le_mul_of_nonneg_left hLt (mul_nonneg hμ hq)]

/-- R9c: both brackets negative for 0 <= e <= e1, ds >= 0, g_lo >= 0 when 25/2 muU q <= theta and
P_m >= 98/25 muU q e1 (numerical side: P_m = 0.0196871, ratio 0.007658 >= e1 = 1/200). -/
theorem n4_small_neg (Pm μU θ q e ds glo e1 : ℝ) (he0 : 0 ≤ e) (he1 : e ≤ e1) (hds : 0 ≤ ds) (hg : 0 ≤ glo)
    (hμθ : 0 ≤ μU + θ) (hμq : 0 ≤ μU * q) (hP : 98 / 25 * μU * q * e1 ≤ Pm) (hθ : 25 / 2 * μU * q ≤ θ) :
    e * (-Pm - 2 * (μU + θ) * ds + 98 / 25 * μU * q * e) + glo * (25 / 2 * μU * q - θ) ≤ 0 := by
  have hb : -Pm - 2 * (μU + θ) * ds + 98 / 25 * μU * q * e ≤ 0 := by
    nlinarith [mul_nonneg hμθ hds, mul_le_mul_of_nonneg_left he1 hμq]
  nlinarith [mul_nonpos_iff.2 (Or.inl ⟨he0, hb⟩), mul_nonpos_iff.2 (Or.inl ⟨hg, (by linarith : 25 / 2 * μU * q - θ ≤ 0)⟩)]

/-- R10a = Theorem 6.2 step (e), coordinate in G: with Gamma0 = eta t0 - muU (1 - a_*), B' = eta(t0+D) + W(a0-1/2) - muU d0,
A0 = W/2, the per-coordinate contribution equals Gamma0 e - l_G. -/
theorem jb_collect_G (η t0 D W a0 μU as d0 e x U br : ℝ) :
    η * t0 * e - (η * (t0 + D) + W * (a0 - 1 / 2)) * x - W / 2 * |x| - br + μU * (U - e)
      = (η * t0 - μU * (1 - as)) * e
        - ((W / 2 + (η * (t0 + D) + W * (a0 - 1 / 2) - μU * d0)) * max x 0
          + (W / 2 - (η * (t0 + D) + W * (a0 - 1 / 2) - μU * d0)) * max (-x) 0 + br + μU * (as * e + d0 * x - U)) := by
  rcases le_total x 0 with h | h
  · rw [abs_of_nonpos h, max_eq_right h, max_eq_left (by linarith : (0:ℝ) ≤ -x)]; ring
  · rw [abs_of_nonneg h, max_eq_left h, max_eq_right (by linarith : -x ≤ 0)]; ring

/-- R10b = Theorem 6.2 step (e), coordinate in T: (sq - m e) + muU (U - e) = Gamma0 e - l_T. -/
theorem jb_collect_T (Γ0 m μU e sq U : ℝ) : (sq - m * e) + μU * (U - e) = Γ0 * e - ((Γ0 + m + μU) * e - sq - μU * U) := by
  ring

/-- R10c = Theorem 6.2 step (f): 0 >= Gamma0 H - losses, losses <= (Psi + 2 eps theta) H, (P3), H > 0: contradiction. -/
theorem jb_close (Γ0 Ψ ε θ H loss : ℝ) (hH : 0 < H) (h0 : Γ0 * H - loss ≤ 0) (hl : loss ≤ (Ψ + 2 * ε * θ) * H)
    (hP3 : Γ0 - Ψ - 2 * ε * θ > 0) : False := by
  nlinarith [mul_pos hP3 hH]

end UCReduction

#print axioms UCReduction.const_ids
#print axioms UCReduction.signed
#print axioms UCReduction.local_d
#print axioms UCReduction.local_e
#print axioms UCReduction.lp_bound
#print axioms UCReduction.branch_bound
#print axioms UCReduction.cert_corner
#print axioms UCReduction.lemT_Lt2
#print axioms UCReduction.n4_small
#print axioms UCReduction.n4_small_neg
#print axioms UCReduction.jb_collect_G
#print axioms UCReduction.jb_close
