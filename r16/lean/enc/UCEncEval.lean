import UCEncR

/-! Union-closed round 16, e369: enclosure layer E3 (D2 step 19, 12 Dec 2026), written by hand.
A reflective interval evaluator: expressions E (rational constants, one real variable, + - * /, log, exp; exp added step 20) with real semantics
E.eval and a rational interval evaluator E.enc (outward rounding to the grid 2^-P; log at rational points by 2-power
reduction and the Taylor bound of UCEncLog, log 2 from UCEncR.log_two_fine). One soundness theorem E.enc_sound; chk_sound
turns one kernel `decide` per constant into a real enclosure. -/
namespace UCEnc
open Real

structure IQ where
  lo : ℚ
  hi : ℚ

abbrev IQ.mem (I : IQ) (x : ℝ) : Prop := ((I.lo : ℚ) : ℝ) ≤ x ∧ x ≤ ((I.hi : ℚ) : ℝ)

def rdn (P : ℕ) (q : ℚ) : ℚ := (⌊q * 2 ^ P⌋ : ℚ) / 2 ^ P
def rup (P : ℕ) (q : ℚ) : ℚ := (⌈q * 2 ^ P⌉ : ℚ) / 2 ^ P

theorem rdn_le (P : ℕ) (q : ℚ) : ((rdn P q : ℚ) : ℝ) ≤ (q : ℝ) := by
  have h : rdn P q ≤ q := by
    unfold rdn; rw [div_le_iff₀ (by positivity)]; exact Int.floor_le _
  exact_mod_cast h

theorem le_rup (P : ℕ) (q : ℚ) : (q : ℝ) ≤ ((rup P q : ℚ) : ℝ) := by
  have h : q ≤ rup P q := by
    unfold rup; rw [le_div_iff₀ (by positivity)]; exact Int.le_ceil _
  exact_mod_cast h

def addI (P : ℕ) (A B : IQ) : IQ := ⟨rdn P (A.lo + B.lo), rup P (A.hi + B.hi)⟩
def subI (P : ℕ) (A B : IQ) : IQ := ⟨rdn P (A.lo - B.hi), rup P (A.hi - B.lo)⟩
def mulI (P : ℕ) (A B : IQ) : IQ :=
  ⟨rdn P (min (min (A.lo * B.lo) (A.lo * B.hi)) (min (A.hi * B.lo) (A.hi * B.hi))),
   rup P (max (max (A.lo * B.lo) (A.lo * B.hi)) (max (A.hi * B.lo) (A.hi * B.hi)))⟩
def invI (P : ℕ) (B : IQ) : Option IQ :=
  if 0 < B.lo ∨ B.hi < 0 then some ⟨rdn P B.hi⁻¹, rup P B.lo⁻¹⟩ else none

theorem addI_sound (P : ℕ) (A B : IQ) (a b : ℝ) (ha : A.mem a) (hb : B.mem b) : (addI P A B).mem (a + b) := by
  obtain ⟨a1, a2⟩ := ha
  obtain ⟨b1, b2⟩ := hb
  have l := rdn_le P (A.lo + B.lo)
  have u := le_rup P (A.hi + B.hi)
  push_cast at l u
  show ((rdn P (A.lo + B.lo) : ℚ) : ℝ) ≤ a + b ∧ a + b ≤ ((rup P (A.hi + B.hi) : ℚ) : ℝ)
  exact And.intro (by linarith) (by linarith)

theorem subI_sound (P : ℕ) (A B : IQ) (a b : ℝ) (ha : A.mem a) (hb : B.mem b) : (subI P A B).mem (a - b) := by
  obtain ⟨a1, a2⟩ := ha
  obtain ⟨b1, b2⟩ := hb
  have l := rdn_le P (A.lo - B.hi)
  have u := le_rup P (A.hi - B.lo)
  push_cast at l u
  show ((rdn P (A.lo - B.hi) : ℚ) : ℝ) ≤ a - b ∧ a - b ≤ ((rup P (A.hi - B.lo) : ℚ) : ℝ)
  exact And.intro (by linarith) (by linarith)

theorem lin_lo' (α p₁ p₂ t : ℝ) (hp : p₁ ≤ t) (hq : t ≤ p₂) : min (α * p₁) (α * p₂) ≤ α * t := by
  rcases le_total 0 α with h | h
  · exact le_trans (min_le_left _ _) (mul_le_mul_of_nonneg_left hp h)
  · exact le_trans (min_le_right _ _) (mul_le_mul_of_nonpos_left hq h)

theorem lin_hi' (α p₁ p₂ t : ℝ) (hp : p₁ ≤ t) (hq : t ≤ p₂) : α * t ≤ max (α * p₁) (α * p₂) := by
  rcases le_total 0 α with h | h
  · exact le_trans (mul_le_mul_of_nonneg_left hq h) (le_max_right _ _)
  · exact le_trans (mul_le_mul_of_nonpos_left hp h) (le_max_left _ _)

theorem mul_lo_real (al ah bl bh a b : ℝ) (h1 : al ≤ a) (h2 : a ≤ ah) (h3 : bl ≤ b) (h4 : b ≤ bh) :
    min (min (al * bl) (al * bh)) (min (ah * bl) (ah * bh)) ≤ a * b := by
  have e1 := lin_lo' al bl bh b h3 h4
  have e2 := lin_lo' ah bl bh b h3 h4
  have e3 := lin_lo' b al ah a h1 h2
  calc min (min (al * bl) (al * bh)) (min (ah * bl) (ah * bh)) ≤ min (al * b) (ah * b) := min_le_min e1 e2
    _ = min (b * al) (b * ah) := by rw [mul_comm al, mul_comm ah]
    _ ≤ b * a := e3
    _ = a * b := mul_comm _ _

theorem mul_hi_real (al ah bl bh a b : ℝ) (h1 : al ≤ a) (h2 : a ≤ ah) (h3 : bl ≤ b) (h4 : b ≤ bh) :
    a * b ≤ max (max (al * bl) (al * bh)) (max (ah * bl) (ah * bh)) := by
  have e1 := lin_hi' al bl bh b h3 h4
  have e2 := lin_hi' ah bl bh b h3 h4
  have e3 := lin_hi' b al ah a h1 h2
  calc a * b = b * a := mul_comm _ _
    _ ≤ max (b * al) (b * ah) := e3
    _ = max (al * b) (ah * b) := by rw [mul_comm b al, mul_comm b ah]
    _ ≤ max (max (al * bl) (al * bh)) (max (ah * bl) (ah * bh)) := max_le_max e1 e2

theorem mulI_sound (P : ℕ) (A B : IQ) (a b : ℝ) (ha : A.mem a) (hb : B.mem b) : (mulI P A B).mem (a * b) := by
  obtain ⟨a1, a2⟩ := ha
  obtain ⟨b1, b2⟩ := hb
  have l := rdn_le P (min (min (A.lo * B.lo) (A.lo * B.hi)) (min (A.hi * B.lo) (A.hi * B.hi)))
  have u := le_rup P (max (max (A.lo * B.lo) (A.lo * B.hi)) (max (A.hi * B.lo) (A.hi * B.hi)))
  push_cast [Rat.cast_min, Rat.cast_max] at l u
  have m1 := mul_lo_real _ _ _ _ a b a1 a2 b1 b2
  have m2 := mul_hi_real _ _ _ _ a b a1 a2 b1 b2
  exact And.intro (le_trans l m1) (le_trans m2 u)

theorem invI_sound (P : ℕ) (B I : IQ) (b : ℝ) (hb : B.mem b) (h : invI P B = some I) : I.mem b⁻¹ := by
  unfold invI at h
  by_cases hc : 0 < B.lo ∨ B.hi < 0
  · rw [if_pos hc] at h
    cases h
    obtain ⟨b1, b2⟩ := hb
    have l := rdn_le P B.hi⁻¹
    have u := le_rup P B.lo⁻¹
    push_cast at l u
    show ((rdn P B.hi⁻¹ : ℚ) : ℝ) ≤ b⁻¹ ∧ b⁻¹ ≤ ((rup P B.lo⁻¹ : ℚ) : ℝ)
    rcases hc with hc | hc
    · have hl : (0 : ℝ) < (B.lo : ℝ) := by exact_mod_cast hc
      have hb0 : (0 : ℝ) < b := by linarith
      have hh : (0 : ℝ) < (B.hi : ℝ) := by linarith
      have i1 : (B.hi : ℝ)⁻¹ ≤ b⁻¹ := (inv_le_inv₀ hh hb0).mpr b2
      have i2 : b⁻¹ ≤ (B.lo : ℝ)⁻¹ := (inv_le_inv₀ hb0 hl).mpr b1
      exact And.intro (le_trans l i1) (le_trans i2 u)
    · have hh : (B.hi : ℝ) < 0 := by exact_mod_cast hc
      have hb0 : b < 0 := by linarith
      have hl : (B.lo : ℝ) < 0 := by linarith
      have i1 : (B.hi : ℝ)⁻¹ ≤ b⁻¹ := (inv_le_inv_of_neg hh hb0).mpr b2
      have i2 : b⁻¹ ≤ (B.lo : ℝ)⁻¹ := (inv_le_inv_of_neg hb0 hl).mpr b1
      exact And.intro (le_trans l i1) (le_trans i2 u)
  · rw [if_neg hc] at h
    cases h

/-- 2-power reduction counters (fuel 200; correctness never depends on them: logPt checks u in [0, 1)) -/
def kdn : ℕ → ℚ → ℕ
  | 0, _ => 0
  | f + 1, y => if y * 2 ≤ 1 then kdn f (y * 2) + 1 else 0
def kup : ℕ → ℚ → ℕ
  | 0, _ => 0
  | f + 1, y => if 1 < y then kup f (y / 2) + 1 else 0

theorem log_dn_mem (x : ℚ) (k n : ℕ) (hx : 0 < x) (h0 : 0 ≤ 1 - x * 2 ^ k) (h1 : 1 - x * 2 ^ k < 1) :
    (((lo1 (1 - x * 2 ^ k) n - k * L2H : ℚ) : ℝ) ≤ Real.log (x : ℝ) ∧
      Real.log (x : ℝ) ≤ ((hi1 (1 - x * 2 ^ k) n - k * L2L : ℚ) : ℝ)) := by
  obtain ⟨a, b⟩ := log_one_sub_mem (1 - x * 2 ^ k) n h0 h1
  obtain ⟨c, d⟩ := log_two_fine
  have hxr : (0 : ℝ) < x := by exact_mod_cast hx
  have e : Real.log (x : ℝ) = Real.log (1 - ((1 - x * 2 ^ k : ℚ) : ℝ)) - (k : ℝ) * Real.log 2 := by
    have : (1 : ℝ) - ((1 - x * 2 ^ k : ℚ) : ℝ) = (x : ℝ) * 2 ^ k := by push_cast; ring
    rw [this, Real.log_mul hxr.ne' (by positivity), Real.log_pow]; ring
  have q1 : (((lo1 (1 - x * 2 ^ k) n - k * L2H : ℚ) : ℝ)) = ((lo1 (1 - x * 2 ^ k) n : ℚ) : ℝ) - (k : ℝ) * ((L2H : ℚ) : ℝ) := by
    push_cast; ring
  have q2 : (((hi1 (1 - x * 2 ^ k) n - k * L2L : ℚ) : ℝ)) = ((hi1 (1 - x * 2 ^ k) n : ℚ) : ℝ) - (k : ℝ) * ((L2L : ℚ) : ℝ) := by
    push_cast; ring
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have m1 := mul_le_mul_of_nonneg_left d hk
  have m2 := mul_le_mul_of_nonneg_left c hk
  rw [e, q1, q2]
  constructor <;> linarith

theorem log_up_mem (x : ℚ) (k n : ℕ) (hx : 0 < x) (h0 : 0 ≤ 1 - x / 2 ^ k) (h1 : 1 - x / 2 ^ k < 1) :
    (((lo1 (1 - x / 2 ^ k) n + k * L2L : ℚ) : ℝ) ≤ Real.log (x : ℝ) ∧
      Real.log (x : ℝ) ≤ ((hi1 (1 - x / 2 ^ k) n + k * L2H : ℚ) : ℝ)) := by
  obtain ⟨a, b⟩ := log_one_sub_mem (1 - x / 2 ^ k) n h0 h1
  obtain ⟨c, d⟩ := log_two_fine
  have hxr : (0 : ℝ) < x := by exact_mod_cast hx
  have e : Real.log (x : ℝ) = Real.log (1 - ((1 - x / 2 ^ k : ℚ) : ℝ)) + (k : ℝ) * Real.log 2 := by
    have : (1 : ℝ) - ((1 - x / 2 ^ k : ℚ) : ℝ) = (x : ℝ) / 2 ^ k := by push_cast; ring
    rw [this, Real.log_div hxr.ne' (by positivity), Real.log_pow]; ring
  have q1 : (((lo1 (1 - x / 2 ^ k) n + k * L2L : ℚ) : ℝ)) = ((lo1 (1 - x / 2 ^ k) n : ℚ) : ℝ) + (k : ℝ) * ((L2L : ℚ) : ℝ) := by
    push_cast; ring
  have q2 : (((hi1 (1 - x / 2 ^ k) n + k * L2H : ℚ) : ℝ)) = ((hi1 (1 - x / 2 ^ k) n : ℚ) : ℝ) + (k : ℝ) * ((L2H : ℚ) : ℝ) := by
    push_cast; ring
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have m1 := mul_le_mul_of_nonneg_left d hk
  have m2 := mul_le_mul_of_nonneg_left c hk
  rw [e, q1, q2]
  constructor <;> linarith

/-- log enclosure at a positive rational (none when the reduction check fails) -/
def logPt (n : ℕ) (x : ℚ) : Option IQ :=
  if x ≤ 1 then
    (if 0 < x ∧ 0 ≤ 1 - x * 2 ^ kdn 200 x ∧ 1 - x * 2 ^ kdn 200 x < 1 then
      some ⟨lo1 (1 - x * 2 ^ kdn 200 x) n - kdn 200 x * L2H, hi1 (1 - x * 2 ^ kdn 200 x) n - kdn 200 x * L2L⟩ else none)
  else
    (if 0 ≤ 1 - x / 2 ^ kup 200 x ∧ 1 - x / 2 ^ kup 200 x < 1 then
      some ⟨lo1 (1 - x / 2 ^ kup 200 x) n + kup 200 x * L2L, hi1 (1 - x / 2 ^ kup 200 x) n + kup 200 x * L2H⟩ else none)

theorem logPt_sound (n : ℕ) (x : ℚ) (I : IQ) (h : logPt n x = some I) : 0 < x ∧ I.mem (Real.log (x : ℝ)) := by
  unfold logPt at h
  by_cases hx1 : x ≤ 1
  · rw [if_pos hx1] at h
    by_cases hc : 0 < x ∧ 0 ≤ 1 - x * 2 ^ kdn 200 x ∧ 1 - x * 2 ^ kdn 200 x < 1
    · rw [if_pos hc] at h
      cases h
      exact And.intro hc.1 (log_dn_mem x _ n hc.1 hc.2.1 hc.2.2)
    · rw [if_neg hc] at h
      cases h
  · rw [if_neg hx1] at h
    have hx : 0 < x := by push_neg at hx1; linarith
    by_cases hc : 0 ≤ 1 - x / 2 ^ kup 200 x ∧ 1 - x / 2 ^ kup 200 x < 1
    · rw [if_pos hc] at h
      cases h
      exact And.intro hx (log_up_mem x _ n hx hc.1 hc.2)
    · rw [if_neg hc] at h
      cases h

def logI (P n : ℕ) (A : IQ) : Option IQ :=
  match logPt n A.lo, logPt n A.hi with
  | some L, some H => some ⟨rdn P L.lo, rup P H.hi⟩
  | _, _ => none

theorem logI_sound (P n : ℕ) (A I : IQ) (a : ℝ) (ha : A.mem a) (h : logI P n A = some I) : I.mem (Real.log a) := by
  unfold logI at h
  rcases hL : logPt n A.lo with _ | L <;> rcases hH : logPt n A.hi with _ | H <;> rw [hL, hH] at h <;> try cases h
  obtain ⟨p0, l1, l2⟩ := logPt_sound n A.lo L hL
  obtain ⟨_, h1, h2⟩ := logPt_sound n A.hi H hH
  obtain ⟨a1, a2⟩ := ha
  have p0r : (0 : ℝ) < (A.lo : ℝ) := by exact_mod_cast p0
  have m1 : Real.log (A.lo : ℝ) ≤ Real.log a := Real.log_le_log p0r a1
  have m2 : Real.log a ≤ Real.log (A.hi : ℝ) := Real.log_le_log (by linarith) a2
  have r1 := rdn_le P L.lo
  have r2 := le_rup P H.hi
  show ((rdn P L.lo : ℚ) : ℝ) ≤ Real.log a ∧ Real.log a ≤ ((rup P H.hi : ℚ) : ℝ)
  exact And.intro (by linarith) (by linarith)

/-- exp: T y n = sum_(m<n) y^m/m! in Q (recursive, evaluated by the kernel) -/
def T (y : ℚ) : ℕ → ℚ
  | 0 => 0
  | n + 1 => T y n + y ^ n / (n.factorial : ℚ)

theorem T_cast (y : ℚ) (n : ℕ) :
    ((T y n : ℚ) : ℝ) = ∑ m ∈ Finset.range n, (y : ℝ) ^ m / (m.factorial : ℝ) := by
  induction n with
  | zero => simp [T]
  | succ n ih => rw [Finset.sum_range_succ, ← ih]; simp only [T]; push_cast; ring

/-- Mathlib's remainder in Real.exp_bound, in Q -/
def errE (y : ℚ) (n : ℕ) : ℚ := |y| ^ n * (((n : ℚ) + 1) / ((n.factorial : ℚ) * n))

/-- exp at a rational y with |y| <= 1 by the Taylor bound (none otherwise) -/
def expPt0 (n : ℕ) (y : ℚ) : Option IQ :=
  if |y| ≤ 1 ∧ 0 < n then some ⟨T y n - errE y n, T y n + errE y n⟩ else none

theorem expPt0_sound (n : ℕ) (y : ℚ) (I : IQ) (h : expPt0 n y = some I) : I.mem (Real.exp (y : ℝ)) := by
  unfold expPt0 at h
  by_cases hc : |y| ≤ 1 ∧ 0 < n
  · rw [if_pos hc] at h
    cases h
    have hy : |(y : ℝ)| ≤ 1 := by
      have : ((|y| : ℚ) : ℝ) ≤ 1 := by exact_mod_cast hc.1
      simpa [Rat.cast_abs] using this
    have key := Real.exp_bound hy hc.2
    have k1 := (abs_le.mp key).1
    have k2 := (abs_le.mp key).2
    have e1 : ((T y n - errE y n : ℚ) : ℝ) = (∑ m ∈ Finset.range n, (y : ℝ) ^ m / (m.factorial : ℝ)) -
        |(y : ℝ)| ^ n * ((n.succ : ℝ) / ((n.factorial : ℝ) * n)) := by
      rw [Rat.cast_sub, T_cast]; unfold errE; push_cast; ring
    have e2 : ((T y n + errE y n : ℚ) : ℝ) = (∑ m ∈ Finset.range n, (y : ℝ) ^ m / (m.factorial : ℝ)) +
        |(y : ℝ)| ^ n * ((n.succ : ℝ) / ((n.factorial : ℝ) * n)) := by
      rw [Rat.cast_add, T_cast]; unfold errE; push_cast; ring
    show ((T y n - errE y n : ℚ) : ℝ) ≤ Real.exp (y : ℝ) ∧ Real.exp (y : ℝ) ≤ ((T y n + errE y n : ℚ) : ℝ)
    rw [e1, e2]
    constructor <;> linarith
  · rw [if_neg hc] at h
    cases h

/-- k squarings of a nonnegative interval (none if a lower end is negative) -/
def sqIter (P : ℕ) : ℕ → IQ → Option IQ
  | 0, I => some I
  | k + 1, I => if 0 ≤ I.lo then sqIter P k ⟨rdn P (I.lo * I.lo), rup P (I.hi * I.hi)⟩ else none

theorem sqIter_sound (P : ℕ) (k : ℕ) : ∀ (I J : IQ) (z : ℝ), I.mem z → sqIter P k I = some J → J.mem (z ^ (2 ^ k)) := by
  induction k with
  | zero =>
    intro I J z hz h
    simp only [sqIter, Option.some.injEq] at h
    subst h
    simpa using hz
  | succ k ih =>
    intro I J z hz h
    simp only [sqIter] at h
    by_cases hc : 0 ≤ I.lo
    · rw [if_pos hc] at h
      obtain ⟨z1, z2⟩ := hz
      have l0 : (0 : ℝ) ≤ (I.lo : ℝ) := by exact_mod_cast hc
      have z0 : (0 : ℝ) ≤ z := le_trans l0 z1
      have l := rdn_le P (I.lo * I.lo)
      have u := le_rup P (I.hi * I.hi)
      push_cast at l u
      have m1 : (I.lo : ℝ) * (I.lo : ℝ) ≤ z * z := mul_le_mul z1 z1 l0 z0
      have m2 : z * z ≤ (I.hi : ℝ) * (I.hi : ℝ) := mul_le_mul z2 z2 z0 (le_trans z0 z2)
      have hm : IQ.mem ⟨rdn P (I.lo * I.lo), rup P (I.hi * I.hi)⟩ (z * z) :=
        And.intro (le_trans l m1) (le_trans m2 u)
      have r := ih _ J (z * z) hm h
      have e : (z * z) ^ (2 ^ k) = z ^ (2 ^ (k + 1)) := by
        rw [show (2 : ℕ) ^ (k + 1) = 2 * 2 ^ k by ring, pow_mul, sq]
      rw [← e]; exact r
    · rw [if_neg hc] at h
      cases h

/-- halvings so that |x / 2^k| <= 1/2 (fuel 64; correctness never depends on it) -/
def kex : ℕ → ℚ → ℕ
  | 0, _ => 0
  | f + 1, y => if 1 / 2 < |y| then kex f (y / 2) + 1 else 0

/-- exp at a rational: exp x = exp(x/2^k)^(2^k), 60 Taylor terms -/
def expPt (P : ℕ) (x : ℚ) : Option IQ :=
  match expPt0 60 (x / 2 ^ kex 64 x) with
  | some I => sqIter P (kex 64 x) I
  | none => none

theorem expPt_sound (P : ℕ) (x : ℚ) (J : IQ) (h : expPt P x = some J) : J.mem (Real.exp (x : ℝ)) := by
  unfold expPt at h
  rcases hI : expPt0 60 (x / 2 ^ kex 64 x) with _ | I <;> rw [hI] at h
  · cases h
  · have m0 := expPt0_sound 60 _ I hI
    have r := sqIter_sound P (kex 64 x) I J _ m0 h
    have e : Real.exp (((x / 2 ^ kex 64 x : ℚ) : ℝ)) ^ (2 ^ kex 64 x) = Real.exp (x : ℝ) := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; field_simp
    rw [e] at r; exact r

def expI (P : ℕ) (A : IQ) : Option IQ :=
  match expPt P A.lo, expPt P A.hi with
  | some L, some H => some ⟨L.lo, H.hi⟩
  | _, _ => none

theorem expI_sound (P : ℕ) (A I : IQ) (a : ℝ) (ha : A.mem a) (h : expI P A = some I) : I.mem (Real.exp a) := by
  unfold expI at h
  rcases hL : expPt P A.lo with _ | L <;> rcases hH : expPt P A.hi with _ | H <;> rw [hL, hH] at h <;> try cases h
  obtain ⟨l1, _⟩ := expPt_sound P A.lo L hL
  obtain ⟨_, h2⟩ := expPt_sound P A.hi H hH
  obtain ⟨a1, a2⟩ := ha
  have m1 : Real.exp (A.lo : ℝ) ≤ Real.exp a := Real.exp_le_exp.mpr a1
  have m2 : Real.exp a ≤ Real.exp (A.hi : ℝ) := Real.exp_le_exp.mpr a2
  show (L.lo : ℝ) ≤ Real.exp a ∧ Real.exp a ≤ (H.hi : ℝ)
  exact And.intro (le_trans l1 m1) (le_trans m2 h2)

inductive E where
  | c : ℚ → E
  | v : E
  | add : E → E → E
  | sub : E → E → E
  | mul : E → E → E
  | div : E → E → E
  | log : E → E
  | exp : E → E

noncomputable def E.eval (x : ℝ) : E → ℝ
  | .c q => (q : ℝ)
  | .v => x
  | .add a b => a.eval x + b.eval x
  | .sub a b => a.eval x - b.eval x
  | .mul a b => a.eval x * b.eval x
  | .div a b => a.eval x / b.eval x
  | .log a => Real.log (a.eval x)
  | .exp a => Real.exp (a.eval x)

def E.enc (P n : ℕ) (X : IQ) : E → Option IQ
  | .c q => some ⟨rdn P q, rup P q⟩
  | .v => some X
  | .add a b => match a.enc P n X, b.enc P n X with
    | some A, some B => some (addI P A B)
    | _, _ => none
  | .sub a b => match a.enc P n X, b.enc P n X with
    | some A, some B => some (subI P A B)
    | _, _ => none
  | .mul a b => match a.enc P n X, b.enc P n X with
    | some A, some B => some (mulI P A B)
    | _, _ => none
  | .div a b => match a.enc P n X, b.enc P n X with
    | some A, some B => match invI P B with
      | some C => some (mulI P A C)
      | none => none
    | _, _ => none
  | .log a => match a.enc P n X with
    | some A => logI P n A
    | none => none
  | .exp a => match a.enc P n X with
    | some A => expI P A
    | none => none

theorem E.enc_sound (P n : ℕ) (X : IQ) (x : ℝ) (hx : X.mem x) (e : E) :
    ∀ I : IQ, e.enc P n X = some I → I.mem (e.eval x) := by
  induction e with
  | c q =>
    intro I h
    simp only [E.enc, Option.some.injEq] at h
    subst h
    exact And.intro (rdn_le P q) (le_rup P q)
  | v =>
    intro I h
    simp only [E.enc, Option.some.injEq] at h
    subst h
    exact hx
  | add a b iha ihb =>
    intro I h
    simp only [E.enc] at h
    rcases ha : a.enc P n X with _ | A <;> rcases hb : b.enc P n X with _ | B <;> rw [ha, hb] at h <;> try cases h
    exact addI_sound P A B _ _ (iha A ha) (ihb B hb)
  | sub a b iha ihb =>
    intro I h
    simp only [E.enc] at h
    rcases ha : a.enc P n X with _ | A <;> rcases hb : b.enc P n X with _ | B <;> rw [ha, hb] at h <;> try cases h
    exact subI_sound P A B _ _ (iha A ha) (ihb B hb)
  | mul a b iha ihb =>
    intro I h
    simp only [E.enc] at h
    rcases ha : a.enc P n X with _ | A <;> rcases hb : b.enc P n X with _ | B <;> rw [ha, hb] at h <;> try cases h
    exact mulI_sound P A B _ _ (iha A ha) (ihb B hb)
  | div a b iha ihb =>
    intro I h
    simp only [E.enc] at h
    rcases ha : a.enc P n X with _ | A <;> rcases hb : b.enc P n X with _ | B <;> rw [ha, hb] at h <;> try cases h
    first | dsimp only at h | simp only at h
    rcases hc : invI P B with _ | C <;> rw [hc] at h <;> cases h
    show (mulI P A C).mem (a.eval x / b.eval x)
    rw [div_eq_mul_inv]
    exact mulI_sound P A C _ _ (iha A ha) (invI_sound P B C _ (ihb B hb) hc)
  | log a iha =>
    intro I h
    simp only [E.enc] at h
    rcases ha : a.enc P n X with _ | A <;> rw [ha] at h
    · cases h
    · exact logI_sound P n A I _ (iha A ha) h
  | exp a iha =>
    intro I h
    simp only [E.enc] at h
    rcases ha : a.enc P n X with _ | A <;> rw [ha] at h
    · cases h
    · exact expI_sound P A I _ (iha A ha) h

/-- one Boolean check per constant, decided by the kernel -/
def chk (P n : ℕ) (X : IQ) (e : E) (lo hi : ℚ) : Bool :=
  match e.enc P n X with
  | some I => decide (lo ≤ I.lo) && decide (I.hi ≤ hi)
  | none => false

theorem chk_sound (P n : ℕ) (X : IQ) (e : E) (lo hi : ℚ) (h : chk P n X e lo hi = true) (x : ℝ) (hx : X.mem x) :
    (lo : ℝ) ≤ e.eval x ∧ e.eval x ≤ (hi : ℝ) := by
  unfold chk at h
  rcases he : e.enc P n X with _ | I <;> rw [he] at h
  · cases h
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨i1, i2⟩ := E.enc_sound P n X x hx e I he
    have c1 : (lo : ℝ) ≤ (I.lo : ℝ) := by exact_mod_cast h.1
    have c2 : (I.hi : ℝ) ≤ (hi : ℝ) := by exact_mod_cast h.2
    exact And.intro (le_trans c1 i1) (le_trans i2 c2)

end UCEnc

#print axioms UCEnc.chk_sound
#print axioms UCEnc.expPt_sound
