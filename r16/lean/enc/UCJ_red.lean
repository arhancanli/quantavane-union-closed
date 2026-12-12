import Mathlib

/-! Union-closed e369, Lemma 4.1 (Sadhu-Ursin Lemma 2.1): J(x,y) = h(I(x,y)) - L phi(x) phi(y) >= 0 on [0,1]^2,
with I(x,y) = xy(1 + tau(1-x)(1-y)), phi(x) = sqrt(h(I(x,x))/L), for every 0 <= tau <= 1/2 and L > 0.
Route: the mixed partial of log h(I(x,w)) is <= 0 on (0,1)^2 (Q_nonpos), so x |-> d/dw log h(I(x,w)) is antitone (P_anti),
so w |-> log h(I(y,w)) - log h(I(x,w)) is antitone for x <= y, which with symmetry gives h(I(x,y))^2 >= h(I(x,x)) h(I(y,y)).
The two "interval integrals" of the manuscript are replaced by the two monotonicity steps (mean value theorem). -/

open Set

namespace UCJ_red

noncomputable def hh (z : ℝ) : ℝ := -z * Real.log z - (1 - z) * Real.log (1 - z)
noncomputable def om (z : ℝ) : ℝ := Real.log (1 - z) - Real.log z
noncomputable def I (τ x y : ℝ) : ℝ := x * y * (1 + τ * (1 - x) * (1 - y))
noncomputable def Ix (τ x y : ℝ) : ℝ := y * (1 + τ * (1 - y) * (1 - 2 * x))
noncomputable def Iy (τ x y : ℝ) : ℝ := x * (1 + τ * (1 - x) * (1 - 2 * y))
noncomputable def Ixy (τ x y : ℝ) : ℝ := 1 + τ * (1 - 2 * x) * (1 - 2 * y)
noncomputable def phi (τ L x : ℝ) : ℝ := Real.sqrt (hh (I τ x x) / L)
noncomputable def J (τ L x y : ℝ) : ℝ := hh (I τ x y) - L * phi τ L x * phi τ L y
/-- d/dw log h(I(x,w)) -/
noncomputable def P (τ x w : ℝ) : ℝ := om (I τ x w) * Iy τ x w / hh (I τ x w)
/-- d/dx P(x,w), the mixed partial of log h(I(x,w)) -/
noncomputable def Q (τ x w : ℝ) : ℝ :=
  ((-(1 / (I τ x w * (1 - I τ x w))) * Ix τ x w * Iy τ x w + om (I τ x w) * Ixy τ x w) * hh (I τ x w)
    - om (I τ x w) * Iy τ x w * (om (I τ x w) * Ix τ x w)) / hh (I τ x w) ^ 2

theorem I_symm (τ x y : ℝ) : I τ x y = I τ y x := by unfold I; ring

/-! ### Derivatives -/

theorem hasDerivAt_hh {z : ℝ} (h0 : 0 < z) (h1 : z < 1) : HasDerivAt hh (om z) z := by
  have hz : z ≠ 0 := h0.ne'
  have h1z : (1 - z) ≠ 0 := by linarith
  have e1 : HasDerivAt (fun z => z * Real.log z) (1 * Real.log z + z * z⁻¹) z :=
    (hasDerivAt_id' z).mul (Real.hasDerivAt_log hz)
  have a : HasDerivAt (fun z : ℝ => 1 - z) (-1) z := by simpa using (hasDerivAt_id' z).const_sub (1 : ℝ)
  have e2 : HasDerivAt (fun z => (1 - z) * Real.log (1 - z))
      ((-1) * Real.log (1 - z) + (1 - z) * ((-1) / (1 - z))) z := a.mul (a.log h1z)
  have e := e1.neg.sub e2
  have k1 : z * z⁻¹ = 1 := mul_inv_cancel₀ hz
  have k2 : (1 - z) * ((-1) / (1 - z)) = -1 := by rw [mul_div_assoc', mul_neg_one, neg_div, div_self h1z]
  show HasDerivAt (fun z => -z * Real.log z - (1 - z) * Real.log (1 - z)) (Real.log (1 - z) - Real.log z) z
  refine (e.congr_deriv (by rw [k1, k2]; ring)).congr_of_eventuallyEq ?_
  exact Filter.Eventually.of_forall (fun w => by simp only [Pi.sub_apply, Pi.neg_apply]; ring)

theorem hasDerivAt_om {z : ℝ} (h0 : 0 < z) (h1 : z < 1) :
    HasDerivAt om (-(1 / (z * (1 - z)))) z := by
  have hz : z ≠ 0 := h0.ne'
  have h1z : (1 - z) ≠ 0 := by linarith
  have a : HasDerivAt (fun z : ℝ => 1 - z) (-1) z := by simpa using (hasDerivAt_id' z).const_sub (1 : ℝ)
  have e := (a.log h1z).sub (Real.hasDerivAt_log hz)
  show HasDerivAt (fun z => Real.log (1 - z) - Real.log z) _ z
  refine e.congr_deriv ?_
  field_simp
  try ring

theorem hasDerivAt_I_x (τ w x : ℝ) : HasDerivAt (fun x => I τ x w) (Ix τ x w) x := by
  have e := ((hasDerivAt_id' x).mul_const w).mul
    (((((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id' x)).const_mul τ).mul_const (1 - w)).const_add 1)
  exact e.congr_deriv (by simp only [Pi.sub_apply]; unfold Ix; ring)

theorem hasDerivAt_I_w (τ c w : ℝ) : HasDerivAt (fun w => I τ c w) (Iy τ c w) w := by
  have e := ((hasDerivAt_id' w).const_mul c).mul
    ((((hasDerivAt_const w (1 : ℝ)).sub (hasDerivAt_id' w)).const_mul (τ * (1 - c))).const_add 1)
  exact e.congr_deriv (by simp only [Pi.sub_apply]; unfold Iy; ring)

theorem hasDerivAt_Iy_x (τ w x : ℝ) : HasDerivAt (fun x => Iy τ x w) (Ixy τ x w) x := by
  have e := (hasDerivAt_id' x).mul
    (((((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id' x)).const_mul τ).mul_const (1 - 2 * w)).const_add 1)
  exact e.congr_deriv (by simp only [Pi.sub_apply]; unfold Ixy; ring)

/-! ### Elementary bounds -/

theorem hh_pos {z : ℝ} (h0 : 0 < z) (h1 : z < 1) : 0 < hh z := by
  unfold hh
  nlinarith [mul_pos h0 (neg_pos.mpr (Real.log_neg h0 h1)),
    mul_pos (sub_pos.mpr h1) (neg_pos.mpr (Real.log_neg (by linarith : (0:ℝ) < 1 - z) (by linarith)))]

theorem hh_nonneg {z : ℝ} (h0 : 0 ≤ z) (h1 : z ≤ 1) : 0 ≤ hh z := by
  unfold hh
  nlinarith [mul_nonneg h0 (neg_nonneg.mpr (Real.log_nonpos h0 h1)),
    mul_nonneg (sub_nonneg.mpr h1) (neg_nonneg.mpr (Real.log_nonpos (by linarith : (0:ℝ) ≤ 1 - z) (by linarith)))]

theorem I_mem {τ x w : ℝ} (hτ0 : 0 ≤ τ) (hτ : τ ≤ 1 / 2) (hx0 : 0 < x) (hx1 : x < 1) (hw0 : 0 < w) (hw1 : w < 1) :
    0 < I τ x w ∧ I τ x w < 1 := by
  have hA : 0 ≤ τ * (1 - x) * (1 - w) := mul_nonneg (mul_nonneg hτ0 (by linarith)) (by linarith)
  have hxw : 0 < x * w := mul_pos hx0 hw0
  constructor
  · unfold I; exact mul_pos hxw (by linarith)
  · unfold I
    have k1 : x * w * (1 - w) ≤ 1 := by nlinarith [mul_pos hxw (by linarith : (0:ℝ) < 1 - w)]
    have k2 : τ * (1 - x) * (1 - w) ≤ (1 - x) * (1 - w) / 2 := by
      nlinarith [mul_pos (by linarith : (0:ℝ) < 1 - x) (by linarith : (0:ℝ) < 1 - w)]
    have k3 : x * w * (τ * (1 - x) * (1 - w)) ≤ x * w * ((1 - x) * (1 - w) / 2) :=
      mul_le_mul_of_nonneg_left k2 hxw.le
    have k4 : x * w * ((1 - x) * (1 - w) / 2) ≤ (1 - x) / 2 := by
      nlinarith [mul_le_mul_of_nonneg_left k1 (by linarith : (0:ℝ) ≤ 1 - x)]
    nlinarith

theorem I_mem_Icc {τ x w : ℝ} (hτ0 : 0 ≤ τ) (hτ : τ ≤ 1 / 2) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    0 ≤ I τ x w ∧ I τ x w ≤ 1 := by
  have hA : 0 ≤ τ * (1 - x) * (1 - w) := mul_nonneg (mul_nonneg hτ0 (by linarith)) (by linarith)
  have hxw : 0 ≤ x * w := mul_nonneg hx0 hw0
  have k1 : x * w * (1 - w) ≤ 1 := by
    nlinarith [mul_nonneg hxw (by linarith : (0:ℝ) ≤ 1 - w), mul_le_mul hx1 hw1 hw0 (by norm_num : (0:ℝ) ≤ 1)]
  have k2 : τ * (1 - x) * (1 - w) ≤ (1 - x) * (1 - w) / 2 := by
    nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ 1 - x) (by linarith : (0:ℝ) ≤ 1 - w)]
  have k3 : x * w * (τ * (1 - x) * (1 - w)) ≤ x * w * ((1 - x) * (1 - w) / 2) := mul_le_mul_of_nonneg_left k2 hxw
  have k4 : x * w * ((1 - x) * (1 - w) / 2) ≤ (1 - x) / 2 := by
    nlinarith [mul_le_mul_of_nonneg_left k1 (by linarith : (0:ℝ) ≤ 1 - x)]
  have k5 : x * w ≤ x := by nlinarith
  constructor
  · unfold I; exact mul_nonneg hxw (by linarith)
  · unfold I; nlinarith

/-- 1 + tau (1-w)(1-2x) >= 1/2 on [0,1]^2 -/
theorem Bge {τ x w : ℝ} (hτ0 : 0 ≤ τ) (hτ : τ ≤ 1 / 2) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    1 / 2 ≤ 1 + τ * (1 - w) * (1 - 2 * x) := by
  nlinarith [mul_nonneg (mul_nonneg hτ0 (by linarith : (0:ℝ) ≤ 1 - w)) (by linarith : (0:ℝ) ≤ 1 - x),
    mul_nonneg hτ0 hw0]

/-- A B C >= tau, the factor inequality of Lemma 4.1. -/
theorem ABC_ge {τ x w : ℝ} (hτ0 : 0 ≤ τ) (hτ : τ ≤ 2) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    τ ≤ (1 + τ * (1 - x) * (1 - w)) * (1 + τ * (1 - w) * (1 - 2 * x)) * (1 + τ * (1 - x) * (1 - 2 * w)) := by
  set A := 1 + τ * (1 - x) * (1 - w) with hAdef
  set B := 1 + τ * (1 - w) * (1 - 2 * x) with hBdef
  set C := 1 + τ * (1 - x) * (1 - 2 * w) with hCdef
  have hA : 1 ≤ A := by
    have := mul_nonneg (mul_nonneg hτ0 (by linarith : (0:ℝ) ≤ 1 - x)) (by linarith : (0:ℝ) ≤ 1 - w); linarith
  have hB : 1 / 2 ≤ B := Bge hτ0 hτ hx0 hx1 hw0 hw1
  have hC : 1 / 2 ≤ C := by
    have := Bge (x := w) (w := x) hτ0 hτ hw0 hw1 hx0 hx1; linarith
  by_cases hb : 1 ≤ B
  · have hAB : 1 ≤ A * B := by nlinarith
    by_cases hc : 1 ≤ C
    · nlinarith
    · nlinarith [mul_le_mul_of_nonneg_right hAB (by linarith : (0:ℝ) ≤ C)]
  · by_cases hc : 1 ≤ C
    · have hAC : 1 ≤ A * C := by nlinarith
      have : A * B * C = B * (A * C) := by ring
      nlinarith [mul_le_mul_of_nonneg_left hAC (by linarith : (0:ℝ) ≤ B)]
    · push_neg at hb hc
      have hx2 : 1 / 2 < x := by
        by_contra hcon; push_neg at hcon
        have := mul_nonneg (mul_nonneg hτ0 (by linarith : (0:ℝ) ≤ 1 - w)) (by linarith : (0:ℝ) ≤ 1 - 2 * x)
        linarith
      have hw2 : 1 / 2 < w := by
        by_contra hcon; push_neg at hcon
        have := mul_nonneg (mul_nonneg hτ0 (by linarith : (0:ℝ) ≤ 1 - x)) (by linarith : (0:ℝ) ≤ 1 - 2 * w)
        linarith
      have p1 : τ * (1 - w) ≤ 1 / 4 := by nlinarith
      have p2 : τ * (1 - w) * (2 * x - 1) ≤ 1 / 4 * 1 :=
        mul_le_mul p1 (by linarith) (by linarith) (by norm_num)
      have q1 : τ * (1 - x) ≤ 1 / 4 := by nlinarith
      have q2 : τ * (1 - x) * (2 * w - 1) ≤ 1 / 4 * 1 :=
        mul_le_mul q1 (by linarith) (by linarith) (by norm_num)
      have hB3 : 3 / 4 ≤ B := by rw [hBdef]; nlinarith
      have hC3 : 3 / 4 ≤ C := by rw [hCdef]; nlinarith
      have hBC : 9 / 16 ≤ B * C := by nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ B - 3 / 4) (by linarith : (0:ℝ) ≤ C - 3 / 4)]
      have : A * B * C = A * (B * C) := by ring
      nlinarith [mul_le_mul_of_nonneg_right hA (by linarith : (0:ℝ) ≤ B * C)]

/-- z I_xy <= (1 + z) I_x I_y, from z I_xy - I_x I_y = tau x^2 w^2 and z I_x I_y = x^2 w^2 A B C. -/
theorem zc_le {τ x w : ℝ} (hτ0 : 0 ≤ τ) (hτ : τ ≤ 1 / 2) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    I τ x w * Ixy τ x w ≤ (1 + I τ x w) * Ix τ x w * Iy τ x w := by
  have key : (1 + I τ x w) * Ix τ x w * Iy τ x w - I τ x w * Ixy τ x w =
      x ^ 2 * w ^ 2 * ((1 + τ * (1 - x) * (1 - w)) * (1 + τ * (1 - w) * (1 - 2 * x)) * (1 + τ * (1 - x) * (1 - 2 * w)) - τ) := by
    unfold I Ix Iy Ixy; ring
  have := mul_nonneg (mul_nonneg (sq_nonneg x) (sq_nonneg w)) (sub_nonneg.mpr (ABC_ge hτ0 hτ hx0 hx1 hw0 hw1))
  linarith

/-! ### The one-variable inequality N(z) >= 0 -/

theorem te {t : ℝ} (ht : 0 ≤ t) : t * Real.exp (-t) ≤ Real.exp (-1) := by
  have h1 : t ≤ Real.exp (t - 1) := by linarith [Real.add_one_le_exp (t - 1)]
  have h2 : Real.exp (t - 1) * Real.exp (-t) = Real.exp (-1) := by rw [← Real.exp_add]; congr 1; ring
  nlinarith [mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-t)).le]

theorem E_lt : Real.exp (-1) < 368 / 1000 := by
  have h := Real.exp_one_gt_d9
  have k : Real.exp (-1) * Real.exp 1 = 1 := by rw [← Real.exp_add]; simp
  nlinarith [Real.exp_pos (-1)]

/-- (1 - z) N(z) >= 0 for 0 < z < 1 with om z > 0 (that is z < 1/2): with H = h(z), w = om z,
H + z(1-z) w^2 - (1-z)(1+z) w H >= 0. -/
theorem Nlem {z : ℝ} (h0 : 0 < z) (h1 : z < 1) (hω : 0 < om z) :
    0 ≤ hh z + z * (1 - z) * om z ^ 2 - (1 - z) * (1 + z) * om z * hh z := by
  set ω := om z with hωdef
  set E := Real.exp (-1) with hEdef
  have h1z : (0:ℝ) < 1 - z := by linarith
  set l := -Real.log (1 - z) with hldef
  have F1 : hh z = z * ω + l := by rw [hωdef, hldef]; unfold hh om; ring
  have F2 : z ≤ l := by have := Real.log_le_sub_one_of_pos h1z; linarith
  have F3 : l * (1 - z) ≤ z := by
    have h := Real.one_sub_inv_le_log_of_pos h1z
    have k : (1 - z) * (1 - z)⁻¹ = 1 := mul_inv_cancel₀ h1z.ne'
    nlinarith [mul_le_mul_of_nonneg_left h h1z.le]
  have hy : Real.exp (-ω) = z / (1 - z) := by
    rw [hωdef]; unfold om
    rw [show -(Real.log (1 - z) - Real.log z) = Real.log z - Real.log (1 - z) by ring, Real.exp_sub,
      Real.exp_log h0, Real.exp_log h1z]
  have hE0 : 0 < E := Real.exp_pos _
  have hE1 : E < 368 / 1000 := E_lt
  -- F5: z w <= (1 - z) E
  have F5 : z * ω ≤ (1 - z) * E := by
    have h := te hω.le
    rw [hy] at h
    have k : ω * (z / (1 - z)) * (1 - z) = z * ω := by field_simp
    nlinarith [mul_le_mul_of_nonneg_right h h1z.le]
  -- F4: z w^2 <= 4 E^2
  have F4 : z * ω ^ 2 ≤ 4 * E ^ 2 := by
    have h := te (t := ω / 2) (by linarith)
    have hsq : Real.exp (-(ω / 2)) * Real.exp (-(ω / 2)) = Real.exp (-ω) := by
      rw [← Real.exp_add]; congr 1; ring
    have hnn : 0 ≤ ω / 2 * Real.exp (-(ω / 2)) := mul_nonneg (by linarith) (Real.exp_pos _).le
    have h2 : (ω / 2 * Real.exp (-(ω / 2))) * (ω / 2 * Real.exp (-(ω / 2))) ≤ E * E := mul_self_le_mul_self hnn h
    have h3 : ω ^ 2 * (z / (1 - z)) ≤ 4 * E ^ 2 := by rw [← hy, ← hsq]; nlinarith
    have k : ω ^ 2 * (z / (1 - z)) * (1 - z) = z * ω ^ 2 := by field_simp
    have h4 : z * ω ^ 2 ≤ 4 * E ^ 2 * (1 - z) := by nlinarith [mul_le_mul_of_nonneg_right h3 h1z.le]
    nlinarith [sq_nonneg E]
  have hzw2 : 0 ≤ z * ω ^ 2 := by positivity
  rw [F1]
  by_cases hk : 0 ≤ 1 - (1 - z ^ 2) * ω
  · have a1 := mul_nonneg (sub_nonneg.mpr F2) hk
    have a2 : 0 ≤ z ^ 3 * ω := by positivity
    have a3 := mul_le_mul_of_nonneg_left F4 h0.le
    have a4 : 0 ≤ z * (1 - 4 * E ^ 2) := mul_nonneg h0.le (by nlinarith)
    have a5 : 0 ≤ z ^ 2 * (z * ω ^ 2) := by positivity
    nlinarith
  · push_neg at hk
    have b1 := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr F3) hk.le
    have g1 : z * (1 - z) * ω ≤ E := by nlinarith [mul_le_mul_of_nonneg_left F5 h1z.le, mul_pos h1z h1z]
    have g2 : z * (1 - z) ^ 2 * ω ^ 2 ≤ 4 * E ^ 2 := by
      have : z * (1 - z) ^ 2 * ω ^ 2 ≤ z * ω ^ 2 := by
        have : (1 - z) ^ 2 ≤ 1 := by nlinarith
        nlinarith [mul_le_mul_of_nonneg_left this hzw2]
      linarith
    have b2 := mul_le_mul_of_nonneg_left g1 h0.le
    have b3 := mul_le_mul_of_nonneg_left g2 h0.le
    have b4 : 0 ≤ z * (1 - E - 4 * E ^ 2) := mul_nonneg h0.le (by nlinarith)
    have key : 0 ≤ (1 - z) * (z * ω + l + z * (1 - z) * ω ^ 2 - (1 - z) * (1 + z) * ω * (z * ω + l)) := by nlinarith
    by_contra hneg; push_neg at hneg; nlinarith [mul_neg_of_pos_of_neg h1z hneg]

/-! ### Sign of the mixed partial -/

theorem num_nonpos {z a b c H ω : ℝ} (hz0 : 0 < z) (hz1 : z < 1) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hH : 0 < H)
    (hzc : z * c ≤ (1 + z) * a * b) (hN : 0 < ω → 0 ≤ H + z * (1 - z) * ω ^ 2 - (1 - z) * (1 + z) * ω * H) :
    (-(1 / (z * (1 - z))) * a * b + ω * c) * H - ω * b * (ω * a) ≤ 0 := by
  have hzz : 0 < z * (1 - z) := mul_pos hz0 (by linarith)
  have hk : 1 / (z * (1 - z)) * (z * (1 - z)) = 1 := one_div_mul_cancel hzz.ne'
  have eq : ((-(1 / (z * (1 - z))) * a * b + ω * c) * H - ω * b * (ω * a)) * (z * (1 - z)) =
      -(a * b * H) + z * (1 - z) * ω * c * H - z * (1 - z) * ω ^ 2 * a * b := by
    linear_combination (-(a * b * H)) * hk
  have hab : 0 < a * b := mul_pos ha hb
  have target : -(a * b * H) + z * (1 - z) * ω * c * H - z * (1 - z) * ω ^ 2 * a * b ≤ 0 := by
    rcases le_or_gt ω 0 with hω | hω
    · have t1 : 0 < a * b * H := mul_pos hab hH
      have t2 : z * (1 - z) * ω * c * H ≤ 0 := by
        have : z * (1 - z) * ω ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hzz.le hω
        exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg this hc.le) hH.le
      have t3 : 0 ≤ z * (1 - z) * ω ^ 2 * a * b := by positivity
      linarith
    · have N := hN hω
      have w1 : 0 ≤ (1 - z) * ω * H := mul_nonneg (mul_nonneg (by linarith) hω.le) hH.le
      have s1 := mul_le_mul_of_nonneg_left hzc w1
      have s2 := mul_nonneg hab.le N
      nlinarith
  by_contra hcon; push_neg at hcon
  nlinarith [mul_pos hcon hzz]

theorem Q_nonpos {τ x w : ℝ} (hτ0 : 0 ≤ τ) (hτ : τ ≤ 1 / 2) (hx0 : 0 < x) (hx1 : x < 1) (hw0 : 0 < w) (hw1 : w < 1) :
    Q τ x w ≤ 0 := by
  obtain ⟨z0, z1⟩ := I_mem hτ0 hτ hx0 hx1 hw0 hw1
  have ha : 0 < Ix τ x w := by
    unfold Ix; exact mul_pos hw0 (by linarith [Bge hτ0 hτ hx0.le hx1.le hw0.le hw1.le])
  have hb : 0 < Iy τ x w := by
    unfold Iy; exact mul_pos hx0 (by linarith [Bge (x := w) (w := x) hτ0 hτ hw0.le hw1.le hx0.le hx1.le])
  have hc : 0 < Ixy τ x w := by
    unfold Ixy
    nlinarith [mul_nonneg hτ0 (mul_nonneg (by linarith : (0:ℝ) ≤ 2 - 2 * x) (by linarith : (0:ℝ) ≤ 2 - 2 * w)),
      mul_nonneg hτ0 (mul_nonneg (by linarith : (0:ℝ) ≤ 2 * x) (by linarith : (0:ℝ) ≤ 2 * w))]
  have hH := hh_pos z0 z1
  have hn := num_nonpos z0 z1 ha hb hc hH (zc_le hτ0 hτ hx0.le hx1.le hw0.le hw1.le) (fun hω => Nlem z0 z1 hω)
  unfold Q
  exact div_nonpos_iff.mpr (Or.inr ⟨hn, by positivity⟩)

/-! ### First and second derivatives of log h(I) -/

theorem hasDerivAt_logw {τ c w : ℝ} (hτ0 : 0 ≤ τ) (hτ : τ ≤ 1 / 2) (hc0 : 0 < c) (hc1 : c < 1) (hw0 : 0 < w)
    (hw1 : w < 1) : HasDerivAt (fun w => Real.log (hh (I τ c w))) (P τ c w) w := by
  obtain ⟨z0, z1⟩ := I_mem hτ0 hτ hc0 hc1 hw0 hw1
  have e0 := (hasDerivAt_hh z0 z1).comp w (hasDerivAt_I_w τ c w)
  have e1 : HasDerivAt (fun w => hh (I τ c w)) (om (I τ c w) * Iy τ c w) w := e0
  exact e1.log (hh_pos z0 z1).ne'

theorem hasDerivAt_P {τ x w : ℝ} (hτ0 : 0 ≤ τ) (hτ : τ ≤ 1 / 2) (hx0 : 0 < x) (hx1 : x < 1) (hw0 : 0 < w)
    (hw1 : w < 1) : HasDerivAt (fun x => P τ x w) (Q τ x w) x := by
  obtain ⟨z0, z1⟩ := I_mem hτ0 hτ hx0 hx1 hw0 hw1
  have eI := hasDerivAt_I_x τ w x
  have eom0 := (hasDerivAt_om z0 z1).comp x eI
  have eom : HasDerivAt (fun x => om (I τ x w)) (-(1 / (I τ x w * (1 - I τ x w))) * Ix τ x w) x := eom0
  have ehh0 := (hasDerivAt_hh z0 z1).comp x eI
  have ehh : HasDerivAt (fun x => hh (I τ x w)) (om (I τ x w) * Ix τ x w) x := ehh0
  exact (eom.mul (hasDerivAt_Iy_x τ w x)).div ehh (hh_pos z0 z1).ne'

/-! ### Two monotonicity steps (the two interval integrals) -/

theorem P_anti {τ w : ℝ} (hτ0 : 0 ≤ τ) (hτ : τ ≤ 1 / 2) (hw0 : 0 < w) (hw1 : w < 1) :
    AntitoneOn (fun x => P τ x w) (Ioo 0 1) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ioo 0 1)
  · intro x hx
    exact (hasDerivAt_P hτ0 hτ hx.1 hx.2 hw0 hw1).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ioo] at hx
    exact (hasDerivAt_P hτ0 hτ hx.1 hx.2 hw0 hw1).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Ioo] at hx
    rw [(hasDerivAt_P hτ0 hτ hx.1 hx.2 hw0 hw1).deriv]
    exact Q_nonpos hτ0 hτ hx.1 hx.2 hw0 hw1

theorem logdiff_anti {τ x y : ℝ} (hτ0 : 0 ≤ τ) (hτ : τ ≤ 1 / 2) (hx0 : 0 < x) (hxy : x ≤ y) (hy1 : y < 1) :
    AntitoneOn (fun w => Real.log (hh (I τ y w)) - Real.log (hh (I τ x w))) (Ioo 0 1) := by
  have hx1 : x < 1 := lt_of_le_of_lt hxy hy1
  have hy0 : 0 < y := lt_of_lt_of_le hx0 hxy
  have hd : ∀ w ∈ Ioo (0:ℝ) 1, HasDerivAt (fun w => Real.log (hh (I τ y w)) - Real.log (hh (I τ x w)))
      (P τ y w - P τ x w) w := fun w hw =>
    (hasDerivAt_logw hτ0 hτ hy0 hy1 hw.1 hw.2).sub (hasDerivAt_logw hτ0 hτ hx0 hx1 hw.1 hw.2)
  apply antitoneOn_of_deriv_nonpos (convex_Ioo 0 1)
  · intro w hw; exact (hd w hw).continuousAt.continuousWithinAt
  · intro w hw; rw [interior_Ioo] at hw; exact (hd w hw).differentiableAt.differentiableWithinAt
  · intro w hw
    rw [interior_Ioo] at hw
    rw [(hd w hw).deriv]
    have := P_anti hτ0 hτ hw.1 hw.2 ⟨hx0, hx1⟩ ⟨hy0, hy1⟩ hxy
    simp only at this
    linarith

/-- h(I(x,x)) h(I(y,y)) <= h(I(x,y))^2 on (0,1)^2. -/
theorem logconc {τ x y : ℝ} (hτ0 : 0 ≤ τ) (hτ : τ ≤ 1 / 2) (hx0 : 0 < x) (hx1 : x < 1) (hy0 : 0 < y) (hy1 : y < 1) :
    hh (I τ x x) * hh (I τ y y) ≤ hh (I τ x y) ^ 2 := by
  have main : ∀ a b : ℝ, 0 < a → a ≤ b → b < 1 → hh (I τ a a) * hh (I τ b b) ≤ hh (I τ a b) ^ 2 := by
    intro a b ha hab hb
    have ha1 : a < 1 := lt_of_le_of_lt hab hb
    have hb0 : 0 < b := lt_of_lt_of_le ha hab
    have g := logdiff_anti hτ0 hτ ha hab hb ⟨ha, ha1⟩ ⟨hb0, hb⟩ hab
    simp only at g
    rw [I_symm τ b a] at g
    obtain ⟨p0, p1⟩ := I_mem hτ0 hτ ha ha1 ha ha1
    obtain ⟨q0, q1⟩ := I_mem hτ0 hτ hb0 hb hb0 hb
    obtain ⟨r0, r1⟩ := I_mem hτ0 hτ ha ha1 hb0 hb
    have P := hh_pos p0 p1
    have Qp := hh_pos q0 q1
    have R := hh_pos r0 r1
    have hl : Real.log (hh (I τ a a) * hh (I τ b b)) ≤ Real.log (hh (I τ a b) ^ 2) := by
      rw [Real.log_mul P.ne' Qp.ne', Real.log_pow]; push_cast; linarith
    exact (Real.log_le_log_iff (mul_pos P Qp) (by positivity)).mp hl
  rcases le_total x y with h | h
  · exact main x y hx0 h hy1
  · have := main y x hy0 h hx1
    rw [I_symm τ y x] at this; linarith

theorem hh_zero : hh 0 = 0 := by simp [hh]
theorem hh_one : hh 1 = 0 := by simp [hh]

theorem phi_edge {τ L x : ℝ} (hx : x = 0 ∨ x = 1) : phi τ L x = 0 := by
  unfold phi
  rcases hx with rfl | rfl
  · simp [I, hh_zero]
  · have : I τ 1 1 = 1 := by unfold I; ring
    rw [this, hh_one]; simp

/-- Lemma 4.1 (Sadhu-Ursin Lemma 2.1): J >= 0 on [0,1]^2. -/
theorem lemma41 {τ L x y : ℝ} (hτ0 : 0 ≤ τ) (hτ : τ ≤ 1 / 2) (hL : 0 < L) (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hy0 : 0 ≤ y) (hy1 : y ≤ 1) : 0 ≤ J τ L x y := by
  obtain ⟨i0, i1⟩ := I_mem_Icc hτ0 hτ hx0 hx1 hy0 hy1
  have hH := hh_nonneg i0 i1
  unfold J
  by_cases hedge : (x = 0 ∨ x = 1) ∨ (y = 0 ∨ y = 1)
  · rcases hedge with hx | hy
    · rw [phi_edge hx]; simp; exact hH
    · rw [phi_edge hy]; simp; exact hH
  · push_neg at hedge
    obtain ⟨⟨hxn0, hxn1⟩, ⟨hyn0, hyn1⟩⟩ := hedge
    have hx0' : 0 < x := lt_of_le_of_ne hx0 (Ne.symm hxn0)
    have hx1' : x < 1 := lt_of_le_of_ne hx1 hxn1
    have hy0' : 0 < y := lt_of_le_of_ne hy0 (Ne.symm hyn0)
    have hy1' : y < 1 := lt_of_le_of_ne hy1 hyn1
    obtain ⟨p0, p1⟩ := I_mem hτ0 hτ hx0' hx1' hx0' hx1'
    obtain ⟨q0, q1⟩ := I_mem hτ0 hτ hy0' hy1' hy0' hy1'
    have a0 := (hh_pos p0 p1).le
    have b0 := (hh_pos q0 q1).le
    have lc := logconc hτ0 hτ hx0' hx1' hy0' hy1'
    set u := L * phi τ L x * phi τ L y with hu
    have u0 : 0 ≤ u := by rw [hu]; unfold phi; positivity
    have u2 : u ^ 2 = hh (I τ x x) * hh (I τ y y) := by
      rw [hu]; unfold phi
      rw [mul_pow, mul_pow, Real.sq_sqrt (div_nonneg a0 hL.le), Real.sq_sqrt (div_nonneg b0 hL.le)]
      field_simp
    by_contra hcon; push_neg at hcon
    have hlt : hh (I τ x y) < u := by linarith
    nlinarith [mul_lt_mul'' hlt hlt hH hH]

end UCJ

#print axioms UCJ_red.lemma41
#print axioms UCJ_red.logconc
#print axioms UCJ_red.Q_nonpos_red
