import Mathlib.Analysis.SpecialFunctions.BinaryEntropy

/-! UCJBfg_red2 (RED CONTROL, D2 step 38: N5 margin made non-strict, 0 <= Gamma0 - Psi - 2 eps theta; the same last step, nlinarith with mul_nonneg, must fail on the false conclusion: at margin 0 nothing contradicts H > 0) (D2 step 37, 12 Dec 2026; hand-written): Theorem JB steps (f) and (g) (manuscript r13/SELF_CONTAINED_v4_e290.md
Sec. 6, proof of Thm 6.2; ROUND16 step 37), as finite algebra over one order (collect_f, fg_one) and averaged over a finite
weighted set of orders (jb_g_avg). Inputs are named hypotheses: hE = the output of (d)-(e) after the delta(a0) bound,
written per order and averaged (A = eta t0 H_G - sum_G [(B' + mu d0) x + (W/2)|x| + bracket] + sum_T [(E sqrt(Qh))^2 - m e]);
hU = budget sum U <= H; hPG, hPT = (P_G), (P_T); hb = sum beta <= 2 eps H; hN5 = Gamma0 - Psi - 2 eps theta > 0.
l_G = (A0 + B') x_+ + (A0 - B') x_- + bracket + mu (a* e + d0 x - U) with A0 = W/2; l_T = (Gamma0 + m + mu) e - (E sqrt)^2 - mu U;
Gamma0 = eta t0 - mu (1 - a*). -/

namespace UCJBfg
open Finset

variable {ι : Type}

lemma posneg (W B x : ℝ) : (W / 2) * |x| + B * x = (W / 2 + B) * max x 0 + (W / 2 - B) * max (-x) 0 := by
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h, max_eq_left h, max_eq_right (by linarith)]; ring
  · rw [abs_of_nonpos h, max_eq_right h, max_eq_left (by linarith)]; ring

noncomputable def lG (A0 B' μ astar d0 x br e U : ℝ) : ℝ :=
  (A0 + B') * max x 0 + (A0 - B') * max (-x) 0 + br + μ * (astar * e + d0 * x - U)
noncomputable def lT (Γ0 m μ e sq U : ℝ) : ℝ := (Γ0 + m + μ) * e - sq - μ * U

noncomputable def Aterm (G T : Finset ι) (e x br sq : ι → ℝ) (η t0 W B' μ d0 m HG : ℝ) : ℝ :=
  η * t0 * HG - ∑ i ∈ G, ((B' + μ * d0) * x i + (W / 2) * |x i| + br i) + ∑ i ∈ T, (sq i - m * e i)

/-- (f): the collection identity for one order -/
theorem collect_f (G T : Finset ι) (e x U br sq : ι → ℝ) (η t0 W B' μ d0 astar m H HG : ℝ)
    (hHG : HG = ∑ i ∈ G, e i) (hH : H = HG + ∑ i ∈ T, e i) :
    (η * t0 - μ * (1 - astar)) * H - ∑ i ∈ G, lG (W / 2) B' μ astar d0 (x i) (br i) (e i) (U i)
        - ∑ i ∈ T, lT (η * t0 - μ * (1 - astar)) m μ (e i) (sq i) (U i)
      = Aterm G T e x br sq η t0 W B' μ d0 m HG + μ * (∑ i ∈ G, U i + ∑ i ∈ T, U i - H) := by
  have hpn : ∀ i ∈ G, lG (W / 2) B' μ astar d0 (x i) (br i) (e i) (U i)
      = (B' + μ * d0) * x i + (W / 2) * |x i| + br i + μ * astar * e i - μ * U i := by
    intro i _
    have := posneg W B' (x i)
    unfold lG
    linear_combination (-1 : ℝ) * this
  rw [sum_congr rfl hpn]
  unfold Aterm lT
  subst hH; subst hHG
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum]
  ring

/-- (f)+(g) for one order: (Gamma0 - Psi - 2 eps theta) H <= A -/
theorem fg_one (G T : Finset ι) (e x U br sq β : ι → ℝ) (η t0 W B' μ d0 astar m H HG Ψ θ ε : ℝ)
    (hHG : HG = ∑ i ∈ G, e i) (hH : H = HG + ∑ i ∈ T, e i)
    (hμ : 0 ≤ μ) (hU : ∑ i ∈ G, U i + ∑ i ∈ T, U i ≤ H)
    (hPG : ∀ i ∈ G, lG (W / 2) B' μ astar d0 (x i) (br i) (e i) (U i) ≤ Ψ * e i + θ * β i)
    (hPT : ∀ i ∈ T, lT (η * t0 - μ * (1 - astar)) m μ (e i) (sq i) (U i) ≤ Ψ * e i + θ * β i)
    (hθ : 0 ≤ θ) (hb : ∑ i ∈ G, β i + ∑ i ∈ T, β i ≤ 2 * ε * H) :
    (η * t0 - μ * (1 - astar) - Ψ - 2 * ε * θ) * H ≤ Aterm G T e x br sq η t0 W B' μ d0 m HG := by
  have hf := collect_f G T e x U br sq η t0 W B' μ d0 astar m H HG hHG hH
  have h1 := sum_le_sum hPG
  have h2 := sum_le_sum hPT
  simp only [sum_add_distrib, ← mul_sum] at h1 h2
  have hm := mul_le_mul_of_nonneg_left (show ∑ i ∈ G, U i + ∑ i ∈ T, U i - H ≤ 0 by linarith) hμ
  have hbt := mul_le_mul_of_nonneg_left hb hθ
  subst hH; subst hHG
  nlinarith [hf, h1, h2, hm, hbt]

/-- (g): averaged over a finite weighted set of orders, A <= 0 on average contradicts N5 when H > 0 -/
theorem jb_g_avg {Ω : Type} [Fintype Ω] (w : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1)
    (G T : Finset ι) (e x U br sq β : Ω → ι → ℝ) (η t0 W B' μ d0 astar m H HG Ψ θ ε : ℝ)
    (hHG : ∀ ω, HG = ∑ i ∈ G, e ω i) (hH : ∀ ω, H = HG + ∑ i ∈ T, e ω i)
    (hE : ∑ ω, w ω * Aterm G T (e ω) (x ω) (br ω) (sq ω) η t0 W B' μ d0 m HG ≤ 0)
    (hμ : 0 ≤ μ) (hU : ∀ ω, ∑ i ∈ G, U ω i + ∑ i ∈ T, U ω i ≤ H)
    (hPG : ∀ ω, ∀ i ∈ G, lG (W / 2) B' μ astar d0 (x ω i) (br ω i) (e ω i) (U ω i) ≤ Ψ * e ω i + θ * β ω i)
    (hPT : ∀ ω, ∀ i ∈ T, lT (η * t0 - μ * (1 - astar)) m μ (e ω i) (sq ω i) (U ω i) ≤ Ψ * e ω i + θ * β ω i)
    (hθ : 0 ≤ θ) (hb : ∀ ω, ∑ i ∈ G, β ω i + ∑ i ∈ T, β ω i ≤ 2 * ε * H)
    (hpos : 0 < H) (hN5 : 0 ≤ η * t0 - μ * (1 - astar) - Ψ - 2 * ε * θ) : False := by
  have k : ∀ ω ∈ (univ : Finset Ω), w ω * ((η * t0 - μ * (1 - astar) - Ψ - 2 * ε * θ) * H)
      ≤ w ω * Aterm G T (e ω) (x ω) (br ω) (sq ω) η t0 W B' μ d0 m HG := fun ω _ =>
    mul_le_mul_of_nonneg_left (fg_one G T (e ω) (x ω) (U ω) (br ω) (sq ω) (β ω) η t0 W B' μ d0 astar m H HG Ψ θ ε
      (hHG ω) (hH ω) hμ (hU ω) (hPG ω) (hPT ω) hθ (hb ω)) (hw ω)
  have s := sum_le_sum k
  rw [← sum_mul, hw1] at s
  nlinarith [mul_nonneg hN5 hpos.le]

end UCJBfg
#print axioms UCJBfg.jb_g_avg
