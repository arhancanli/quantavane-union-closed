import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Chebyshev

/-! Union-closed round 16, reduction pieces R11-R15 (hand-written, D2 step 21, 12 Dec 2026): the FINITE-LAW layers of
Lemma 4.2 and Section 7 of the written proof (v7). Every law in the reduction is the law of Q_i = P(A_i = 1 | A_<i) for a
finite family, so it has finite support: a law is (S, w, X) with w >= 0, sum w = 1; a CIID coupling is (Z, nu, mu_z) with
nu >= 0, sum nu = 1 and conditional laws mu_z on the same support. -/
namespace UCReduction
open Finset

/-- R11 = Lemma 4.2(a), coupling half: E_K J = V - L E[t_Z^2] for J(x,y) = hI(x,y) - L phi(x) phi(y),
K = sum_z nu_z mu_z (x) mu_z. -/
theorem ekj_eq {ζ ι : Type*} (Z : Finset ζ) (S : Finset ι) (ν : ζ → ℝ) (μ : ζ → ι → ℝ) (hI : ι → ι → ℝ) (φ : ι → ℝ) (L : ℝ) :
    ∑ z ∈ Z, ν z * ∑ x ∈ S, ∑ y ∈ S, μ z x * μ z y * (hI x y - L * φ x * φ y)
      = ∑ z ∈ Z, ν z * ∑ x ∈ S, ∑ y ∈ S, μ z x * μ z y * hI x y - L * ∑ z ∈ Z, ν z * (∑ x ∈ S, μ z x * φ x) ^ 2 := by
  have inner : ∀ z, ∑ x ∈ S, ∑ y ∈ S, μ z x * μ z y * (hI x y - L * φ x * φ y)
      = ∑ x ∈ S, ∑ y ∈ S, μ z x * μ z y * hI x y - L * (∑ x ∈ S, μ z x * φ x) ^ 2 := by
    intro z
    rw [sq, Finset.sum_mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun y _ => by ring)
  rw [Finset.sum_congr rfl (fun z _ => by rw [inner z]), Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun z _ => by ring)

/-- R12 = integration of a symmetric kernel lower bound against mu (x) mu (used for Lemma 4.2(b) from (I2)/(I3), and for (c)
from (I4) inside each conditional law mu_z): if K(x,y) >= a[f(x)g(y) + f(y)g(x)] + c[k(x) + k(y)] on the support, then
E K >= 2a (E f)(E g) + 2c E k. -/
theorem kernel_int {ι : Type*} (S : Finset ι) (μ : ι → ℝ) (hμ : ∀ i ∈ S, 0 ≤ μ i) (h1 : ∑ i ∈ S, μ i = 1)
    (K : ι → ι → ℝ) (f g k : ι → ℝ) (a c : ℝ)
    (hK : ∀ i ∈ S, ∀ j ∈ S, a * (f i * g j + f j * g i) + c * (k i + k j) ≤ K i j) :
    2 * a * (∑ i ∈ S, μ i * f i) * (∑ i ∈ S, μ i * g i) + 2 * c * ∑ i ∈ S, μ i * k i
      ≤ ∑ i ∈ S, ∑ j ∈ S, μ i * μ j * K i j := by
  have lower : ∑ i ∈ S, ∑ j ∈ S, μ i * μ j * (a * (f i * g j + f j * g i) + c * (k i + k j))
      ≤ ∑ i ∈ S, ∑ j ∈ S, μ i * μ j * K i j :=
    Finset.sum_le_sum (fun i hi => Finset.sum_le_sum (fun j hj =>
      mul_le_mul_of_nonneg_left (hK i hi j hj) (mul_nonneg (hμ i hi) (hμ j hj))))
  have row : ∀ i, ∑ j ∈ S, μ i * μ j * (a * (f i * g j + f j * g i) + c * (k i + k j))
      = a * (μ i * f i) * (∑ j ∈ S, μ j * g j) + a * (μ i * g i) * (∑ j ∈ S, μ j * f j)
        + c * (μ i * k i) * (∑ j ∈ S, μ j) + c * μ i * (∑ j ∈ S, μ j * k j) := by
    intro i
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun j _ => by ring)
  have tot : ∑ i ∈ S, ∑ j ∈ S, μ i * μ j * (a * (f i * g j + f j * g i) + c * (k i + k j))
      = 2 * a * (∑ i ∈ S, μ i * f i) * (∑ i ∈ S, μ i * g i) + 2 * c * ∑ i ∈ S, μ i * k i := by
    rw [Finset.sum_congr rfl (fun i _ => row i)]
    simp only [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, h1]
    ring
  linarith

/-- R13 = Jensen for the square (Lemma 4.2(b), E v^2 >= vbar^2), finite law. -/
theorem jensen_sq {ι : Type*} (S : Finset ι) (μ : ι → ℝ) (hμ : ∀ i ∈ S, 0 ≤ μ i) (h1 : ∑ i ∈ S, μ i = 1) (v : ι → ℝ) :
    (∑ i ∈ S, μ i * v i) ^ 2 ≤ ∑ i ∈ S, μ i * v i ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq S (fun i => Real.sqrt (μ i)) (fun i => Real.sqrt (μ i) * v i)
  have e1 : ∑ i ∈ S, Real.sqrt (μ i) * (Real.sqrt (μ i) * v i) = ∑ i ∈ S, μ i * v i :=
    Finset.sum_congr rfl (fun i hi => by rw [← mul_assoc, Real.mul_self_sqrt (hμ i hi)])
  have e2 : ∑ i ∈ S, Real.sqrt (μ i) ^ 2 = 1 := by
    rw [← h1]; exact Finset.sum_congr rfl (fun i hi => Real.sq_sqrt (hμ i hi))
  have e3 : ∑ i ∈ S, (Real.sqrt (μ i) * v i) ^ 2 = ∑ i ∈ S, μ i * v i ^ 2 :=
    Finset.sum_congr rfl (fun i hi => by rw [mul_pow, Real.sq_sqrt (hμ i hi)])
  rw [e1, e2, e3, one_mul] at h
  exact h

/-- R14 = the covariance step of Lemma 4.2(d): with 0 <= b_z <= 1, t = E t_Z, B = E b_Z, y = sqrt Var(t_Z):
t B <= E(t_Z b_Z) + y sqrt B. -/
theorem cov_cs {ζ : Type*} (Z : Finset ζ) (ν tz bz : ζ → ℝ) (hν : ∀ z ∈ Z, 0 ≤ ν z) (hν1 : ∑ z ∈ Z, ν z = 1)
    (hb0 : ∀ z ∈ Z, 0 ≤ bz z) (hb1 : ∀ z ∈ Z, bz z ≤ 1) (t B : ℝ) (ht : t = ∑ z ∈ Z, ν z * tz z)
    (hB : B = ∑ z ∈ Z, ν z * bz z) :
    t * B ≤ ∑ z ∈ Z, ν z * (tz z * bz z) + Real.sqrt (∑ z ∈ Z, ν z * (tz z - t) ^ 2) * Real.sqrt B := by
  have eS : ∑ z ∈ Z, ν z * ((tz z - t) * (bz z - B)) = ∑ z ∈ Z, ν z * (tz z * bz z) - t * B := by
    have : ∑ z ∈ Z, ν z * ((tz z - t) * (bz z - B)) = ∑ z ∈ Z, ν z * (tz z * bz z) - B * ∑ z ∈ Z, ν z * tz z
        - t * ∑ z ∈ Z, ν z * bz z + t * B * ∑ z ∈ Z, ν z := by
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun z _ => by ring)
    rw [this, ← ht, ← hB, hν1]; ring
  have eQ : ∑ z ∈ Z, ν z * (bz z - B) ^ 2 = ∑ z ∈ Z, ν z * bz z ^ 2 - B ^ 2 := by
    have : ∑ z ∈ Z, ν z * (bz z - B) ^ 2 = ∑ z ∈ Z, ν z * bz z ^ 2 - 2 * B * ∑ z ∈ Z, ν z * bz z
        + B ^ 2 * ∑ z ∈ Z, ν z := by
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun z _ => by ring)
    rw [this, ← hB, hν1]; ring
  have hQB : ∑ z ∈ Z, ν z * (bz z - B) ^ 2 ≤ B := by
    have : ∑ z ∈ Z, ν z * bz z ^ 2 ≤ ∑ z ∈ Z, ν z * bz z :=
      Finset.sum_le_sum (fun z hz => mul_le_mul_of_nonneg_left (by nlinarith [hb0 z hz, hb1 z hz]) (hν z hz))
    rw [eQ, ← hB] at *; nlinarith [sq_nonneg B, hB ▸ this]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Z (fun z => Real.sqrt (ν z) * (tz z - t)) (fun z => Real.sqrt (ν z) * (bz z - B))
  have c1 : ∑ z ∈ Z, Real.sqrt (ν z) * (tz z - t) * (Real.sqrt (ν z) * (bz z - B))
      = ∑ z ∈ Z, ν z * ((tz z - t) * (bz z - B)) :=
    Finset.sum_congr rfl (fun z hz => by
      rw [show Real.sqrt (ν z) * (tz z - t) * (Real.sqrt (ν z) * (bz z - B))
        = (Real.sqrt (ν z) * Real.sqrt (ν z)) * ((tz z - t) * (bz z - B)) by ring, Real.mul_self_sqrt (hν z hz)])
  have c2 : ∀ u : ζ → ℝ, ∑ z ∈ Z, (Real.sqrt (ν z) * u z) ^ 2 = ∑ z ∈ Z, ν z * u z ^ 2 :=
    fun u => Finset.sum_congr rfl (fun z hz => by rw [mul_pow, Real.sq_sqrt (hν z hz)])
  rw [c1, c2 (fun z => tz z - t), c2 (fun z => bz z - B)] at hcs
  set P := ∑ z ∈ Z, ν z * (tz z - t) ^ 2
  set Q := ∑ z ∈ Z, ν z * (bz z - B) ^ 2
  have hP : 0 ≤ P := Finset.sum_nonneg (fun z hz => mul_nonneg (hν z hz) (sq_nonneg _))
  have habs : |∑ z ∈ Z, ν z * ((tz z - t) * (bz z - B))| ≤ Real.sqrt P * Real.sqrt Q := by
    rw [← Real.sqrt_mul hP]; exact Real.abs_le_sqrt hcs
  have hsq : Real.sqrt P * Real.sqrt Q ≤ Real.sqrt P * Real.sqrt B :=
    mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hQB) (Real.sqrt_nonneg _)
  have := neg_abs_le (∑ z ∈ Z, ν z * ((tz z - t) * (bz z - B)))
  rw [eS] at this habs
  linarith

/-- R15 = Section 7, dual certificate in expectation: if Phi >= 0 at every support point then
E psi <= y0 + (y1-y2) s + (y3-y4) t - y5 e - y6 d D_m (s, t, e, D_m the expectations of id, phi, h, qL phi - omega). -/
theorem cert_expect {ι : Type*} (S : Finset ι) (w : ι → ℝ) (hw : ∀ i ∈ S, 0 ≤ w i) (hw1 : ∑ i ∈ S, w i = 1) (X : ι → ℝ)
    (φ h ω ψ : ℝ → ℝ) (y0 y1 y2 y3 y4 y5 y6 d qL : ℝ)
    (hΦ : ∀ i ∈ S, 0 ≤ y0 + (y1 - y2) * X i + (y3 - y4) * φ (X i) - y5 * h (X i) - y6 * d * (qL * φ (X i) - ω (X i))
      - ψ (X i)) :
    ∑ i ∈ S, w i * ψ (X i) ≤ y0 + (y1 - y2) * (∑ i ∈ S, w i * X i) + (y3 - y4) * (∑ i ∈ S, w i * φ (X i))
      - y5 * (∑ i ∈ S, w i * h (X i)) - y6 * d * (∑ i ∈ S, w i * (qL * φ (X i) - ω (X i))) := by
  have key : ∑ i ∈ S, w i * (y0 + (y1 - y2) * X i + (y3 - y4) * φ (X i) - y5 * h (X i)
      - y6 * d * (qL * φ (X i) - ω (X i)) - ψ (X i))
      = y0 * (∑ i ∈ S, w i) + (y1 - y2) * (∑ i ∈ S, w i * X i) + (y3 - y4) * (∑ i ∈ S, w i * φ (X i))
        - y5 * (∑ i ∈ S, w i * h (X i)) - y6 * d * (∑ i ∈ S, w i * (qL * φ (X i) - ω (X i)))
        - ∑ i ∈ S, w i * ψ (X i) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  have hnn := Finset.sum_nonneg (fun i hi => mul_nonneg (hw i hi) (hΦ i hi))
  rw [key, hw1] at hnn
  linarith

end UCReduction

#print axioms UCReduction.ekj_eq
#print axioms UCReduction.kernel_int
#print axioms UCReduction.jensen_sq
#print axioms UCReduction.cov_cs
#print axioms UCReduction.cert_expect
