import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecificLimits.Basic

/-! UCSeries (D2 step 23, 12 Dec 2026; hand-written): Lemma 7.2 (i), (ii), (iii) of the paper (v7), exact form of F.
  lam u = u + (1 - u) log(1 - u),  cc k = 1 / (k (k - 1))  (= 0 for k = 0, 1 in Lean's division).
(i)   `lam_series`: HasSum (k ↦ cc k u^k) (lam u) for 0 ≤ u ≤ 1 (u < 1 from Mathlib's series of -log(1 - u) by partial
      fractions 1/(k(k-1)) = 1/(k-1) - 1/k; u = 1 by telescoping, ∑ cc k = 1 = lam 1).
(ii)  `hdiff_series`: for x, y ∈ [0,1], ∑_k cc k (x - x^k)(y - y^k) = y h(x) + x h(y) - h(xy), i.e.
      F(x,y) = qL φ(x)φ(y) - ∑_k cc k (x - x^k)(y - y^k) (`F_series`, any value Φ in place of qLφ(x)φ(y)).
(iii) `EF_series`: for a finite law (weights μ on points X_i ∈ [0,1]),
      ∑_k cc k (∑_i μ_i (X_i - X_i^k))^2 = E_{μ⊗μ}[y h(x) + x h(y) - h(xy)], so EF = qLt^2 - ∑_k c_k (s - E X^k)^2.
Standard axioms only. -/

open Real Finset Filter Topology

namespace UCSeries

noncomputable def lam (u : ℝ) : ℝ := u + (1 - u) * log (1 - u)
noncomputable def cc (k : ℕ) : ℝ := 1 / ((k : ℝ) * ((k : ℝ) - 1))

lemma cc_zero : cc 0 = 0 := by simp [cc]
lemma cc_one : cc 1 = 0 := by simp [cc]
lemma cc_add_two (n : ℕ) : cc (n + 2) = 1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 2) := by
  unfold cc; push_cast
  rw [show ((n : ℝ) + 2) - 1 = (n : ℝ) + 1 by ring]
  have h1 : (n : ℝ) + 1 ≠ 0 := by positivity
  have h2 : (n : ℝ) + 2 ≠ 0 := by positivity
  field_simp; ring
lemma cc_nonneg (k : ℕ) : 0 ≤ cc k := by
  rcases k with _ | k
  · simp [cc]
  · unfold cc; push_cast; rw [show (k : ℝ) + 1 - 1 = k by ring]; positivity

theorem lam_series_lt {u : ℝ} (h0 : 0 ≤ u) (h1 : u < 1) : HasSum (fun k => cc k * u ^ k) (lam u) := by
  have habs : |u| < 1 := by rw [abs_lt]; constructor <;> linarith
  have hL := Real.hasSum_pow_div_log_of_abs_lt_one habs
  have hA : HasSum (fun n : ℕ => u ^ (n + 2) / ((n : ℝ) + 1)) (u * -log (1 - u)) := by
    have e : (fun n : ℕ => u ^ (n + 2) / ((n : ℝ) + 1)) = fun n : ℕ => u * (u ^ (n + 1) / ((n : ℝ) + 1)) := by
      funext n; ring
    rw [e]; exact hL.mul_left u
  have hB : HasSum (fun n : ℕ => u ^ (n + 2) / ((n : ℝ) + 2)) (-log (1 - u) - u) := by
    have := (hasSum_nat_add_iff' 1).mpr hL
    simp only [range_one, sum_singleton] at this
    convert this using 1
    · funext n; push_cast; ring
    · simp
  have hC := hA.sub hB
  have hD : HasSum (fun n : ℕ => cc (n + 2) * u ^ (n + 2)) (lam u) := by
    have e : (fun n : ℕ => cc (n + 2) * u ^ (n + 2)) =
        fun n : ℕ => u ^ (n + 2) / ((n : ℝ) + 1) - u ^ (n + 2) / ((n : ℝ) + 2) := by
      funext n; rw [cc_add_two]; ring
    rw [e]; convert hC using 1; simp only [lam]; ring
  refine (hasSum_nat_add_iff' 2).mp ?_
  have hz : ∑ i ∈ range 2, cc i * u ^ i = 0 := by simp [Finset.sum_range_succ, cc_zero, cc_one]
  rw [hz, sub_zero]; exact hD

lemma cc_partial (N : ℕ) : ∑ i ∈ range (N + 2), cc i = 1 - 1 / ((N : ℝ) + 1) := by
  induction N with
  | zero => simp [Finset.sum_range_succ, cc_zero, cc_one]
  | succ N ih =>
    rw [show N + 1 + 2 = (N + 2) + 1 by ring, Finset.sum_range_succ, ih, cc_add_two]; push_cast; ring

theorem cc_sum : HasSum cc 1 := by
  rw [hasSum_iff_tendsto_nat_of_nonneg cc_nonneg, ← Filter.tendsto_add_atTop_iff_nat 2]
  simp_rw [cc_partial]
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_one_div_add_atTop_nhds_zero_nat

/-- Lemma 7.2 (i) on the closed interval -/
theorem lam_series {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) : HasSum (fun k => cc k * u ^ k) (lam u) := by
  rcases lt_or_eq_of_le h1 with h | h
  · exact lam_series_lt h0 h
  · subst h; simpa [lam] using cc_sum

lemma hdiff_alg (x y : ℝ) :
    binEntropy (x * y) - y * binEntropy x - x * binEntropy y = x * lam y + y * lam x - x * y - lam (x * y) := by
  simp only [binEntropy_eq_negMulLog_add_negMulLog_one_sub, negMulLog, lam]
  by_cases hx : x = 0
  · subst hx; simp
  by_cases hy : y = 0
  · subst hy; simp
  rw [Real.log_mul hx hy]; ring

/-- Lemma 7.2 (ii): ∑_k cc k (x - x^k)(y - y^k) = y h(x) + x h(y) - h(xy) on [0,1]^2 -/
theorem hdiff_series {x y : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    HasSum (fun k => cc k * ((x - x ^ k) * (y - y ^ k))) (y * binEntropy x + x * binEntropy y - binEntropy (x * y)) := by
  have hX := lam_series hx0 hx1
  have hY := lam_series hy0 hy1
  have hXY := lam_series (mul_nonneg hx0 hy0) (by nlinarith)
  have h := (((hY.mul_left x).add (hX.mul_left y)).sub ((cc_sum.mul_right (x * y)).add hXY)).neg
  convert h using 1
  · funext k; rw [mul_pow]; ring
  · have := hdiff_alg x y; linarith

theorem F_series {x y : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (Φ : ℝ) :
    binEntropy (x * y) + Φ - y * binEntropy x - x * binEntropy y = Φ - ∑' k, cc k * ((x - x ^ k) * (y - y ^ k)) := by
  rw [(hdiff_series hx0 hx1 hy0 hy1).tsum_eq]; ring

/-- Lemma 7.2 (iii) for a finite law -/
theorem EF_series {ι : Type*} [Fintype ι] (μ X : ι → ℝ) (hX0 : ∀ i, 0 ≤ X i) (hX1 : ∀ i, X i ≤ 1) :
    HasSum (fun k => cc k * (∑ i, μ i * (X i - X i ^ k)) ^ 2)
      (∑ i, ∑ j, μ i * μ j * (X j * binEntropy (X i) + X i * binEntropy (X j) - binEntropy (X i * X j))) := by
  have h : HasSum (fun k => ∑ i, ∑ j, μ i * μ j * (cc k * ((X i - X i ^ k) * (X j - X j ^ k))))
      (∑ i, ∑ j, μ i * μ j * (X j * binEntropy (X i) + X i * binEntropy (X j) - binEntropy (X i * X j))) :=
    hasSum_sum (fun i _ => hasSum_sum (fun j _ =>
      (hdiff_series (hX0 i) (hX1 i) (hX0 j) (hX1 j)).mul_left (μ i * μ j)))
  convert h using 1
  funext k
  rw [sq, Finset.sum_mul_sum]
  simp_rw [Finset.mul_sum]
  apply sum_congr rfl; intro i _; apply sum_congr rfl; intro j _; ring

end UCSeries

#print axioms UCSeries.lam_series
#print axioms UCSeries.cc_sum
#print axioms UCSeries.hdiff_series
#print axioms UCSeries.F_series
#print axioms UCSeries.EF_series
