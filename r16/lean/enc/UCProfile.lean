import UCProto
import Mathlib.RingTheory.Polynomial.Bernstein

/-! UCProfile (D2 step 23, 12 Dec 2026; hand-written).
(1) Theorem 6.2 (a), first half, in EVERY order: for any permutation σ of the coordinates, ∑_k U_k ≤ log |S| for the
    reordered law (the reordered family is again product-closed and has the same size). `sumU_le_any_order`.
(2) Lemma 5.2 (iii) in finite form, with the averaging over orders (Theorem 6.2 (b)/(d)): N ~ Bin(d, 1 - a0) independent
    of a uniformly random order π from any finite set of orders; with incr π j the j-th chain increment of order π and
    a_j = E_π incr π j:
      E_{π,N} ∑_{j<N} incr π j = ∑_{j<d} a_j P(N > j)        (`avg_orders`, Finset.sum_comm; `tail_swap`)
      ∑_{j<d} P(N > j) = E N = d (1 - a0)                    (`bin_mean`, Mathlib bernsteinPolynomial.sum_smul)
      δ(a0) := E H(A_S) - (1 - a0) H_G = ∑_j (a_j - e*)[P(N > j) - (1 - a0)]
            ≤ (a0 - 1/2)(H_G - d e*) + (1/2) ∑_j |a_j - e*|  (`lemma52_iii`), with H_G = ∑_j a_j.
    (P(N > j) for j = 0..d-1 is the paper's P(N ≥ j) for j = 1..d.) Standard axioms only. -/

open Real Finset

namespace UCProfile
open UCEntropy UCProto

/-- (1) Theorem 6.2 (a), first half, for every order σ of the coordinates. -/
theorem sumU_le_any_order (n : ℕ) (σ : Equiv.Perm (Fin n)) (p : (Fin n → Bool) → ℝ) (hp : ∀ ω, 0 ≤ p ω)
    (hp1 : ∑ ω, p ω = 1) (S : Finset (Fin n → Bool)) (hS : ∀ ω, p ω ≠ 0 → ω ∈ S)
    (hcl : ∀ a ∈ S, ∀ b ∈ S, (fun i => a i && b i) ∈ S) :
    ∑ k ∈ range n, U n (fun ν => p (fun i => ν (σ.symm i))) k ≤ log S.card := by
  set e : (Fin n → Bool) ≃ (Fin n → Bool) := Equiv.arrowCongr σ (Equiv.refl Bool) with he
  have hev : ∀ ν, p (fun i => ν (σ.symm i)) = p (e ν) := fun ν => congrArg p (funext fun i => by simp [he])
  have hinj : Function.Injective (fun ω : Fin n → Bool => fun i => ω (σ i)) := by
    intro a b h; funext i; have := congrFun h (σ.symm i); simpa using this
  have hcard : (S.image (fun ω : Fin n → Bool => fun i => ω (σ i))).card = S.card := card_image_of_injective _ hinj
  rw [← hcard]
  apply sumU_le_log_card n _ (fun ν => hp _) _ _ _ _
  · rw [← hp1]; exact Fintype.sum_equiv e _ _ hev
  · intro ν hν
    rw [mem_image]; exact ⟨_, hS _ hν, funext fun i => by simp⟩
  · intro a ha b hb
    rw [mem_image] at ha hb ⊢
    obtain ⟨a', ha', rfl⟩ := ha; obtain ⟨b', hb', rfl⟩ := hb
    exact ⟨_, hcl a' ha' b' hb', rfl⟩

/-- the binomial law Bin(d, x) -/
noncomputable def bin (d : ℕ) (x : ℝ) (m : ℕ) : ℝ := (d.choose m : ℝ) * x ^ m * (1 - x) ^ (d - m)

lemma bin_nonneg (d : ℕ) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (m : ℕ) : 0 ≤ bin d x m := by
  unfold bin; have : 0 ≤ 1 - x := by linarith
  positivity

lemma bin_sum (d : ℕ) (x : ℝ) : ∑ m ∈ range (d + 1), bin d x m = 1 := by
  have h := congrArg (Polynomial.eval x) (bernsteinPolynomial.sum ℝ d)
  simpa [Polynomial.eval_finset_sum, bernsteinPolynomial, bin] using h

lemma bin_mean (d : ℕ) (x : ℝ) : ∑ m ∈ range (d + 1), (m : ℝ) * bin d x m = d * x := by
  have h := congrArg (Polynomial.eval x) (bernsteinPolynomial.sum_smul ℝ d)
  simpa [Polynomial.eval_finset_sum, bernsteinPolynomial, bin, nsmul_eq_mul, mul_assoc] using h

/-- tail-sum swap: ∑_m P(m) ∑_{j<m} a_j = ∑_{j<d} a_j P(N > j) for a law P on {0, ..., d} -/
lemma tail_swap (d : ℕ) (P a : ℕ → ℝ) :
    ∑ m ∈ range (d + 1), P m * ∑ j ∈ range m, a j
      = ∑ j ∈ range d, a j * ∑ m ∈ range (d + 1), (if j < m then P m else 0) := by
  have h1 : ∀ m ∈ range (d + 1), ∑ j ∈ range m, a j = ∑ j ∈ range d, (if j < m then a j else 0) := by
    intro m hm; rw [← Finset.sum_filter]; congr 1; ext j; simp only [mem_range, mem_filter] at hm ⊢; omega
  rw [sum_congr rfl (fun m hm => by rw [h1 m hm])]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply sum_congr rfl; intro j _; apply sum_congr rfl; intro m _
  split_ifs <;> ring

/-- averaging over a finite set of orders (uniform) and N: E_{o,N} ∑_{j<N} incr o j = ∑_{j<d} a_j P(N > j) -/
theorem avg_orders {ι : Type*} (Ords : Finset ι) (incr : ι → ℕ → ℝ) (d : ℕ) (P : ℕ → ℝ) :
    ∑ m ∈ range (d + 1), P m * ((1 / (Ords.card : ℝ)) * ∑ o ∈ Ords, ∑ j ∈ range m, incr o j)
      = ∑ j ∈ range d, ((1 / (Ords.card : ℝ)) * ∑ o ∈ Ords, incr o j) * ∑ m ∈ range (d + 1), (if j < m then P m else 0) := by
  rw [← tail_swap d P (fun j => (1 / (Ords.card : ℝ)) * ∑ o ∈ Ords, incr o j)]
  apply sum_congr rfl; intro m _
  rw [← Finset.mul_sum, Finset.sum_comm]

/-- LEMMA 5.2 (iii), finite form: with w_j = P(N > j), N ~ Bin(d, 1 - a0), and any reals a_j, e*:
δ = ∑_j a_j w_j - (1 - a0) ∑_j a_j equals ∑_j (a_j - e*)(w_j - (1 - a0)) and is at most
(a0 - 1/2)(∑_j a_j - d e*) + (1/2) ∑_j |a_j - e*|. -/
theorem lemma52_iii (d : ℕ) (a0 es : ℝ) (ha0 : 0 ≤ a0) (ha1 : a0 ≤ 1) (a : ℕ → ℝ) :
    let w : ℕ → ℝ := fun j => ∑ m ∈ range (d + 1), (if j < m then bin d (1 - a0) m else 0)
    let δ := ∑ j ∈ range d, a j * w j - (1 - a0) * ∑ j ∈ range d, a j
    δ = ∑ j ∈ range d, (a j - es) * (w j - (1 - a0)) ∧
      δ ≤ (a0 - 1 / 2) * (∑ j ∈ range d, a j - d * es) + 1 / 2 * ∑ j ∈ range d, |a j - es| := by
  intro w δ
  have hx0 : 0 ≤ 1 - a0 := by linarith
  have hx1 : 1 - a0 ≤ 1 := by linarith
  have hb := bin_nonneg d hx0 hx1
  have hw0 : ∀ j, 0 ≤ w j := fun j => sum_nonneg (fun m _ => by split_ifs; exact hb m; exact le_rfl)
  have hw1 : ∀ j, w j ≤ 1 := by
    intro j; rw [← bin_sum d (1 - a0)]
    exact sum_le_sum (fun m _ => by split_ifs; exact le_rfl; exact hb m)
  have hsum : ∑ j ∈ range d, w j = d * (1 - a0) := by
    have := tail_swap d (bin d (1 - a0)) (fun _ => (1 : ℝ))
    simp only [sum_const, card_range, nsmul_eq_mul, mul_one, one_mul] at this
    rw [← this, ← bin_mean d (1 - a0)]
    apply sum_congr rfl; intro m _; ring
  have hid : δ = ∑ j ∈ range d, (a j - es) * (w j - (1 - a0)) := by
    have key : ∀ j, (a j - es) * (w j - (1 - a0)) = a j * w j - (1 - a0) * a j - es * w j + (1 - a0) * es :=
      fun j => by ring
    rw [sum_congr rfl (fun j _ => key j), sum_add_distrib, sum_sub_distrib, sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, sum_const, card_range, nsmul_eq_mul, hsum]
    simp only [δ]; ring
  refine ⟨hid, ?_⟩
  rw [hid]
  have hterm : ∀ j ∈ range d, (a j - es) * (w j - (1 - a0)) ≤ (a0 - 1 / 2) * (a j - es) + 1 / 2 * |a j - es| := by
    intro j _
    have h0 := hw0 j; have h1 := hw1 j
    rcases abs_cases (a j - es) with ⟨h, hs⟩ | ⟨h, hs⟩ <;> rw [h] <;> nlinarith
  calc ∑ j ∈ range d, (a j - es) * (w j - (1 - a0))
      ≤ ∑ j ∈ range d, ((a0 - 1 / 2) * (a j - es) + 1 / 2 * |a j - es|) := sum_le_sum hterm
    _ = (a0 - 1 / 2) * (∑ j ∈ range d, a j - d * es) + 1 / 2 * ∑ j ∈ range d, |a j - es| := by
      rw [sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]

end UCProfile

#print axioms UCProfile.sumU_le_any_order
#print axioms UCProfile.bin_sum
#print axioms UCProfile.bin_mean
#print axioms UCProfile.tail_swap
#print axioms UCProfile.avg_orders
#print axioms UCProfile.lemma52_iii
