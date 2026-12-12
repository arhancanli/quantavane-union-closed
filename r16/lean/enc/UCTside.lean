import UCTheta
import UCBracket
import UCEntropy2

/-! UCTside (D2 step 35, 12 Dec 2026; hand-written): Theorem 6.2 (d)-(e) with a T side (G = [0,g), T = [g,n), g <= n)
(NOTEBOOK 13.3 (c)-(e); paper proof r16/ROUND16.md, step 35).
Compatible orders: τ a permutation of G = [0,g), extended to Fin n by the identity on T (`ext`, Perm.extendDomain).
For such an order the N-prefix is the image of τ's N-prefix (`S_ext`), so the subset law is SU's S_Θ on G (UCPrefixLaw).
fG(T) = H(A_T) for T ⊆ G (`fG`), fG(∅) = 0.
`real_T` (one realisation (τ, N), N <= g):
  Phi_G(S) + Σ_{k∈[g,n)} tT_k(τ) <= Σ_{k<g} brk_k(τ)
(the order-τ (13.1) of UCOrder.real13_1_tc_order with the aT terms of G\S bounded by the brackets, UCBracket.coord_bracket).
`avg_T` (fixed Θ = t, τ uniform on Perm(Fin g), N ~ Bin(g, 1-t)):
  lin_G(t) + (1/g!) Σ_τ Σ_{[g,n)} tT_k(τ) <= (1/g!) Σ_τ Σ_{k<g} brk_k(τ).
`thm62d_T` (Θ-integrated with UCTheta.theta_bracket):
  (bm g - D fG(G)) η - (κ-D)/(1-b0) δ_G(a0) + (1/g!) Σ_τ Σ_{[g,n)} tT_k(τ) <= (1/g!) Σ_τ Σ_{k<g} brk_k(τ).
The T terms are carried per order (NOTEBOOK 13.3 (f)-(g) apply (P_T) per order), so no order-invariance of tT is needed.
Still assumed (named hypotheses): (I8) for the conditional laws (hI8); the F-kernel inequality hFb (N8 (d)). -/

open Real Finset intervalIntegral MeasureTheory

namespace UCTside
open UCEntropy UCProto UCFibre UCThm62d UCThm62d2 UCSubset UCOrder UCBracket

/-- the coordinate j < g as an element of Fin n. -/
def embF {n g : ℕ} (hg : g ≤ n) (j : Fin g) : Fin n := ((Fin.castLEquiv hg) j : Fin n)

theorem e_val {n g : ℕ} (hg : g ≤ n) (j : Fin g) : ((embF hg j : Fin n) : ℕ) = (j : ℕ) := rfl

def emb {n g : ℕ} (hg : g ≤ n) : Fin g ↪ Fin n :=
  ⟨embF hg, fun a b h => (Fin.castLEquiv hg).injective (Subtype.ext h)⟩

/-- a permutation of G extended by the identity on T. -/
def extG {n g : ℕ} (hg : g ≤ n) (τ : Equiv.Perm (Fin g)) : Equiv.Perm (Fin n) :=
  τ.extendDomain (Fin.castLEquiv hg)

theorem ext_symm_e {n g : ℕ} (hg : g ≤ n) (τ : Equiv.Perm (Fin g)) (j : Fin g) :
    (extG hg τ).symm (embF hg j) = embF hg (τ.symm j) := by
  unfold extG embF; rw [Equiv.Perm.extendDomain_symm]; exact Equiv.Perm.extendDomain_apply_image _ _ _

theorem ext_symm_T {n g : ℕ} (hg : g ≤ n) (τ : Equiv.Perm (Fin g)) (i : Fin n) (hi : ¬ (i : ℕ) < g) :
    (extG hg τ).symm i = i := by
  unfold extG; rw [Equiv.Perm.extendDomain_symm]; exact Equiv.Perm.extendDomain_apply_not_subtype _ _ hi

theorem S_ext {n g : ℕ} (hg : g ≤ n) (τ : Equiv.Perm (Fin g)) {N : ℕ} (hN : N ≤ g) :
    UCPrefixLaw.S N (extG hg τ) = (UCPrefixLaw.S N τ).map (emb hg) := by
  ext i
  rw [UCPrefixLaw.mem_S, Finset.mem_map]
  constructor
  · intro h
    by_cases hi : (i : ℕ) < g
    · obtain ⟨j, hj⟩ : ∃ j : Fin g, embF hg j = i :=
        ⟨(Fin.castLEquiv hg).symm ⟨i, hi⟩, by unfold embF; rw [Equiv.apply_symm_apply]⟩
      refine ⟨j, ?_, hj⟩
      rw [UCPrefixLaw.mem_S]
      rw [← hj, ext_symm_e, e_val] at h
      exact h
    · exfalso
      rw [ext_symm_T hg τ i hi] at h
      omega
  · rintro ⟨j, hj, rfl⟩
    rw [UCPrefixLaw.mem_S] at hj
    show ((extG hg τ).symm (embF hg j) : ℕ) < N
    rw [ext_symm_e, e_val]; exact hj

/-- H(A_T) for T ⊆ G. -/
noncomputable def fG {n g : ℕ} (hg : g ≤ n) (p : (Fin n → Bool) → ℝ) (T : Finset (Fin g)) : ℝ :=
  fH p (T.map (emb hg))

theorem fG_empty {n g : ℕ} (hg : g ≤ n) {p : (Fin n → Bool) → ℝ} (hp1 : ∑ ω, p ω = 1) : fG hg p ∅ = 0 := by
  have hm : (mask (∅ : Finset (Fin n)) : (Fin n → Bool) → (Fin n → Bool)) = fun _ => fun _ => false := by
    funext ω i; simp [mask]
  unfold fG fH; rw [Finset.map_empty, hm]; exact UCEntropy.ent_const hp1 _

/-- one realisation (τ, N): (13.1) with the T side, the G\S aT terms bounded by the brackets. -/
theorem real_T {n g : ℕ} (hg : g ≤ n) (τ : Equiv.Perm (Fin g)) {N : ℕ} (hN : N ≤ g)
    (Fam : Finset (Fin n → Bool)) (hFam : Fam.Nonempty)
    (hcl : ∀ a ∈ Fam, ∀ b ∈ Fam, (fun i => a i && b i) ∈ Fam) {δ : ℝ} (hδ0 : -1 ≤ δ) (hδ1 : δ ≤ 1) (hτ : δ ^ 2 ≤ 1 / 2)
    {L : ℝ} (hL : 0 < L) (q m : ℝ) (hq : 0 ≤ q) (hm : 1 + q = 2 * m)
    (hFb : ∀ x y : ℝ, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
      0 ≤ binEntropy (x * y) + q * L * UCJ.phi (δ ^ 2) L x * UCJ.phi (δ ^ 2) L y - y * binEntropy x - x * binEntropy y)
    (hp : ∀ ω, 0 ≤ unif Fam ω) (hp1 : ∑ ω, unif Fam ω = 1) {κ C : ℝ} {R : ℝ → ℝ} (hI8 : UCThm62c.I8 κ C R)
    (D bm : ℝ) :
    UCThm62d3.Phi g (fG hg (unif Fam)) D κ bm (UCPrefixLaw.S N τ)
      + ∑ k ∈ Ico g n, tT n (pσ (extG hg τ) (unif Fam)) m k
      ≤ ∑ k ∈ range g, brk n (pσ (extG hg τ) (unif Fam)) C R D bm m k := by
  have h := real13_1_tc_order (extG hg τ) hN hg Fam hFam hcl hδ0 hδ1 hτ hL q m hq hm hFb hp hp1 hI8
  have hSN : UCPrefixLaw.S N (extG hg τ) = (UCPrefixLaw.S N τ).map (emb hg) := S_ext hg τ hN
  have hSg : UCPrefixLaw.S g (extG hg τ) = (univ : Finset (Fin g)).map (emb hg) := by
    rw [S_ext hg τ le_rfl, UCOrder.S_univ]
  have e1 : fH (unif Fam) ((univ : Finset (Fin g)).map (emb hg)) = fG hg (unif Fam) univ := rfl
  have e2 : fH (unif Fam) ((UCPrefixLaw.S N τ).map (emb hg)) = fG hg (unif Fam) (UCPrefixLaw.S N τ) := rfl
  have hk : ∑ i ∈ UCPrefixLaw.S g (extG hg τ) \ UCPrefixLaw.S N (extG hg τ),
        (fH (unif Fam) (insert i (UCPrefixLaw.S N (extG hg τ))) - fH (unif Fam) (UCPrefixLaw.S N (extG hg τ)))
      = ∑ j ∈ univ \ UCPrefixLaw.S N τ,
        (fG hg (unif Fam) (insert j (UCPrefixLaw.S N τ)) - fG hg (unif Fam) (UCPrefixLaw.S N τ)) := by
    rw [hSg, hSN, ← Finset.map_sdiff, Finset.sum_map]
    apply sum_congr rfl; intro j _
    unfold fG; rw [Finset.map_insert]
  rw [hk, hSg, hSN, e1, e2] at h
  have hq' : ∀ ν, 0 ≤ pσ (extG hg τ) (unif Fam) ν := fun ν => hp _
  have hq1 : ∑ ν, pσ (extG hg τ) (unif Fam) ν = 1 := by rw [pσ_sum]; exact hp1
  have hch : ∑ k ∈ Ico N g, eK n (pσ (extG hg τ) (unif Fam)) k
      = ent (pσ (extG hg τ) (unif Fam)) (pre n g) - ent (pσ (extG hg τ) (unif Fam)) (pre n N) := by
    rw [UCThm62c2.ent_pre_chain n hq' hq1 g, UCThm62c2.ent_pre_chain n hq' hq1 N, sum_Ico_eq_sub _ hN]
    rfl
  rw [ent_pre (extG hg τ) hp g, ent_pre (extG hg τ) hp N, hSg, hSN, e1, e2] at hch
  have hone : ∑ k ∈ Ico N g, (1 : ℝ) = (g : ℝ) - (N : ℝ) := by
    rw [sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one, Nat.cast_sub hN]
  have hsum : ∑ k ∈ Ico N g, (aT n (pσ (extG hg τ) (unif Fam)) C R m k + D * eK n (pσ (extG hg τ) (unif Fam)) k - bm)
      = ∑ k ∈ Ico N g, aT n (pσ (extG hg τ) (unif Fam)) C R m k + D * ∑ k ∈ Ico N g, eK n (pσ (extG hg τ) (unif Fam)) k
        - bm * ∑ k ∈ Ico N g, (1 : ℝ) := by
    simp only [sum_sub_distrib, sum_add_distrib, mul_sum, mul_one]
  have hlow : ∑ k ∈ Ico N g, (- brk n (pσ (extG hg τ) (unif Fam)) C R D bm m k)
      ≤ ∑ k ∈ Ico N g, (aT n (pσ (extG hg τ) (unif Fam)) C R m k + D * eK n (pσ (extG hg τ) (unif Fam)) k - bm) :=
    sum_le_sum (fun k _ => coord_bracket n (pσ (extG hg τ) (unif Fam)) C R D bm m k)
  have hsub : ∑ k ∈ Ico N g, brk n (pσ (extG hg τ) (unif Fam)) C R D bm m k
      ≤ ∑ k ∈ range g, brk n (pσ (extG hg τ) (unif Fam)) C R D bm m k :=
    sum_le_sum_of_subset_of_nonneg (fun k hk => mem_range.2 (mem_Ico.1 hk).2)
      (fun k _ _ => brk_nonneg n (pσ (extG hg τ) (unif Fam)) C R D bm m k)
  rw [sum_neg_distrib, hsum, hch, hone] at hlow
  have hcard : ((UCPrefixLaw.S N τ).card : ℝ) = (N : ℝ) := by
    rw [UCPrefixLaw.S_card, min_eq_right hN]
  unfold UCThm62d3.Phi
  rw [hcard]
  linarith

/-- fixed Θ = t: average over τ uniform on Perm(Fin g) and N ~ Bin(g, 1 - t). -/
theorem avg_T {n g : ℕ} (hg : g ≤ n)
    (Fam : Finset (Fin n → Bool)) (hFam : Fam.Nonempty)
    (hcl : ∀ a ∈ Fam, ∀ b ∈ Fam, (fun i => a i && b i) ∈ Fam) {δ : ℝ} (hδ0 : -1 ≤ δ) (hδ1 : δ ≤ 1) (hτ : δ ^ 2 ≤ 1 / 2)
    {L : ℝ} (hL : 0 < L) (q m : ℝ) (hq : 0 ≤ q) (hm : 1 + q = 2 * m)
    (hFb : ∀ x y : ℝ, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
      0 ≤ binEntropy (x * y) + q * L * UCJ.phi (δ ^ 2) L x * UCJ.phi (δ ^ 2) L y - y * binEntropy x - x * binEntropy y)
    (hp : ∀ ω, 0 ≤ unif Fam ω) (hp1 : ∑ ω, unif Fam ω = 1) {κ C : ℝ} {R : ℝ → ℝ} (hI8 : UCThm62c.I8 κ C R)
    (D bm t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (bm * g - D * fG hg (unif Fam) univ) * t + D * delta g (fG hg (unif Fam)) t
        - κ * (delta g (fG hg (unif Fam)) t - t * delta' g (fG hg (unif Fam)) t)
      ≤ (1 / g.factorial : ℝ) * ∑ τ : Equiv.Perm (Fin g), ∑ k ∈ range g, brk n (pσ (extG hg τ) (unif Fam)) C R D bm m k
        - (1 / g.factorial : ℝ) * ∑ τ : Equiv.Perm (Fin g), ∑ k ∈ Ico g n, tT n (pσ (extG hg τ) (unif Fam)) m k := by
  rw [← UCPrefixLaw.avg_fixed_orders g (fG hg (unif Fam)) D κ bm t]
  have hsumX : ∀ X : ℝ, ∑ N ∈ range (g + 1), (1 / g.factorial : ℝ) * UCProfile.bin g (1 - t) N * X
      = (1 / g.factorial : ℝ) * X := by
    intro X; rw [← sum_mul, ← mul_sum, UCProfile.bin_sum, mul_one]
  have hτs : ∀ τ : Equiv.Perm (Fin g),
      ∑ N ∈ range (g + 1), (1 / g.factorial : ℝ) * UCProfile.bin g (1 - t) N
          * UCThm62d3.Phi g (fG hg (unif Fam)) D κ bm (UCPrefixLaw.S N τ)
        + (1 / g.factorial : ℝ) * ∑ k ∈ Ico g n, tT n (pσ (extG hg τ) (unif Fam)) m k
      ≤ (1 / g.factorial : ℝ) * ∑ k ∈ range g, brk n (pσ (extG hg τ) (unif Fam)) C R D bm m k := by
    intro τ
    have hs : ∑ N ∈ range (g + 1), (1 / g.factorial : ℝ) * UCProfile.bin g (1 - t) N
          * (UCThm62d3.Phi g (fG hg (unif Fam)) D κ bm (UCPrefixLaw.S N τ)
            + ∑ k ∈ Ico g n, tT n (pσ (extG hg τ) (unif Fam)) m k)
        ≤ ∑ N ∈ range (g + 1), (1 / g.factorial : ℝ) * UCProfile.bin g (1 - t) N
          * ∑ k ∈ range g, brk n (pσ (extG hg τ) (unif Fam)) C R D bm m k := by
      apply sum_le_sum
      intro N hN
      have hNg : N ≤ g := Nat.lt_succ_iff.1 (mem_range.1 hN)
      have hw : 0 ≤ (1 / g.factorial : ℝ) * UCProfile.bin g (1 - t) N :=
        mul_nonneg (by positivity) (UCProfile.bin_nonneg g (by linarith) (by linarith) N)
      exact mul_le_mul_of_nonneg_left
        (real_T hg τ hNg Fam hFam hcl hδ0 hδ1 hτ hL q m hq hm hFb hp hp1 hI8 D bm) hw
    have e1 : ∑ N ∈ range (g + 1), (1 / g.factorial : ℝ) * UCProfile.bin g (1 - t) N
          * (UCThm62d3.Phi g (fG hg (unif Fam)) D κ bm (UCPrefixLaw.S N τ)
            + ∑ k ∈ Ico g n, tT n (pσ (extG hg τ) (unif Fam)) m k)
        = ∑ N ∈ range (g + 1), (1 / g.factorial : ℝ) * UCProfile.bin g (1 - t) N
            * UCThm62d3.Phi g (fG hg (unif Fam)) D κ bm (UCPrefixLaw.S N τ)
          + (1 / g.factorial : ℝ) * ∑ k ∈ Ico g n, tT n (pσ (extG hg τ) (unif Fam)) m k := by
      rw [← hsumX (∑ k ∈ Ico g n, tT n (pσ (extG hg τ) (unif Fam)) m k), ← sum_add_distrib]; exact sum_congr rfl (fun N _ => by ring)
    rw [e1, hsumX (∑ k ∈ range g, brk n (pσ (extG hg τ) (unif Fam)) C R D bm m k)] at hs
    exact hs
  have hS := sum_le_sum (fun τ (_ : τ ∈ (univ : Finset (Equiv.Perm (Fin g)))) => hτs τ)
  have eT : ∑ τ : Equiv.Perm (Fin g), (1 / g.factorial : ℝ) * ∑ k ∈ Ico g n, tT n (pσ (extG hg τ) (unif Fam)) m k
      = (1 / g.factorial : ℝ) * ∑ τ : Equiv.Perm (Fin g), ∑ k ∈ Ico g n, tT n (pσ (extG hg τ) (unif Fam)) m k := by
    rw [mul_sum]
  have eB : ∑ τ : Equiv.Perm (Fin g), (1 / g.factorial : ℝ) * ∑ k ∈ range g, brk n (pσ (extG hg τ) (unif Fam)) C R D bm m k
      = (1 / g.factorial : ℝ) * ∑ τ : Equiv.Perm (Fin g), ∑ k ∈ range g, brk n (pσ (extG hg τ) (unif Fam)) C R D bm m k := by
    rw [mul_sum]
  rw [sum_add_distrib, eT, eB] at hS
  linarith

/-- Theorem 6.2 (d)-(e) with the T side, Θ-integrated (density K t^(-β-1) on [a0, 1]). -/
theorem thm62d_T {n g : ℕ} (hg : g ≤ n)
    (Fam : Finset (Fin n → Bool)) (hFam : Fam.Nonempty)
    (hcl : ∀ a ∈ Fam, ∀ b ∈ Fam, (fun i => a i && b i) ∈ Fam) {δ : ℝ} (hδ0 : -1 ≤ δ) (hδ1 : δ ≤ 1) (hτ : δ ^ 2 ≤ 1 / 2)
    {L : ℝ} (hL : 0 < L) (q m : ℝ) (hq : 0 ≤ q) (hm : 1 + q = 2 * m)
    (hFb : ∀ x y : ℝ, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
      0 ≤ binEntropy (x * y) + q * L * UCJ.phi (δ ^ 2) L x * UCJ.phi (δ ^ 2) L y - y * binEntropy x - x * binEntropy y)
    (hp : ∀ ω, 0 ≤ unif Fam ω) (hp1 : ∑ ω, unif Fam ω = 1) {κ C : ℝ} {R : ℝ → ℝ} (hI8 : UCThm62c.I8 κ C R)
    (D bm a0 β b0 K : ℝ) (hκ : 0 < κ) (ha0 : 0 < a0) (ha1 : a0 < 1) (hβ : β = 1 - D / κ) (hβ0 : 0 < β)
    (hb0 : b0 = a0 ^ β) (hb1 : b0 ≠ 1) (hK : K = β * b0 / (1 - b0)) :
    (bm * g - D * fG hg (unif Fam) univ) * (∫ t in a0..1, t * (K * t ^ (-β - 1)))
        - (κ - D) / (1 - b0) * delta g (fG hg (unif Fam)) a0
        + (1 / g.factorial : ℝ) * ∑ τ : Equiv.Perm (Fin g), ∑ k ∈ Ico g n, tT n (pσ (extG hg τ) (unif Fam)) m k
      ≤ (1 / g.factorial : ℝ) * ∑ τ : Equiv.Perm (Fin g), ∑ k ∈ range g, brk n (pσ (extG hg τ) (unif Fam)) C R D bm m k := by
  have h := UCTheta.theta_bracket g (fG hg (unif Fam)) (fG_empty hg hp1) κ D a0 β b0 K bm
    ((1 / g.factorial : ℝ) * ∑ τ : Equiv.Perm (Fin g), ∑ k ∈ range g, brk n (pσ (extG hg τ) (unif Fam)) C R D bm m k
      - (1 / g.factorial : ℝ) * ∑ τ : Equiv.Perm (Fin g), ∑ k ∈ Ico g n, tT n (pσ (extG hg τ) (unif Fam)) m k)
    hκ ha0 ha1 hβ hβ0 hb0 hb1 hK
    (fun t ht0 ht1 => avg_T hg Fam hFam hcl hδ0 hδ1 hτ hL q m hq hm hFb hp hp1 hI8 D bm t (by linarith) ht1)
  linarith

end UCTside

#print axioms UCTside.S_ext
#print axioms UCTside.fG_empty
#print axioms UCTside.real_T
#print axioms UCTside.avg_T
#print axioms UCTside.thm62d_T
