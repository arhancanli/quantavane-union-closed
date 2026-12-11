import Mathlib.Data.Real.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import UCN8Data_e369

/-! Union-closed round 16, e369: soundness of the core-Lean N8 (a)(b)(c) checker (UCN8Data_e369.data_ok) over the reals.
Real hypotheses: P = (A0+B')e*, M = (A0-B')e*, BM = b_m m, DE = d0 e*, QL = q ln 2, m = 1 - c* lie on the stated side of
Program A's rational enclosures. Conclusion: S0 <= m - eps, and every (s, t) in [S0, 1] x [0, 1] lies in a certificate box
[sl, sh] x [tl, th] on which every branch (sp, be, dl) has multipliers y1..y6 >= 0 with scalar bound <= 0. -/
namespace UCN8e369

theorem cover {α : Type} : ∀ (l : List (ℚ × α)) (a : ℚ) (x : ℝ), a < lastK a l → (a : ℝ) ≤ x →
    x ≤ ((lastK a l : ℚ) : ℝ) → ∃ e ∈ walk a l, ((e.1 : ℚ) : ℝ) ≤ x ∧ x ≤ ((e.2.1 : ℚ) : ℝ) := by
  intro l
  induction l with
  | nil => intro a x h _ _; simp [lastK] at h
  | cons p r ih =>
    intro a x _ hax hxl
    by_cases hxb : x ≤ ((p.1 : ℚ) : ℝ)
    · exact ⟨(a, p.1, p.2), by simp [walk], hax, hxb⟩
    · push_neg at hxb
      have hl : lastK a (p :: r) = lastK p.1 r := rfl
      rw [hl] at hxl
      have hbl : p.1 < lastK p.1 r := by exact_mod_cast (lt_of_lt_of_le hxb hxl)
      obtain ⟨e, he, h1, h2⟩ := ih p.1 x hbl hxb.le hxl
      exact ⟨e, by simp [walk, he], h1, h2⟩

noncomputable def realBound (P M BM DE QL : ℝ) (sl sh tl th : ℚ) (sp be : Bool) (y : Y) : ℝ :=
  (if sp then -P else M) + (if be then BM else 0) - (MU : ℝ) * DE - (MU : ℝ) * (QL * ((tl : ℝ) * (th : ℝ)))
  + (C2 : ℝ) * sl + y.y0 + y.y1 * sh - y.y2 * sl + y.y3 * th - y.y4 * tl - y.y5 * (ZZ : ℝ)

theorem brOK_sound (P M BM DE QL : ℝ) (hP : ((PLO : ℚ) : ℝ) ≤ P) (hM : M ≤ ((MHI : ℚ) : ℝ))
    (hBM : BM ≤ ((BMHI : ℚ) : ℝ)) (hDE : ((DELO : ℚ) : ℝ) ≤ DE) (hQL : ((QLLO : ℚ) : ℝ) ≤ QL)
    (sl sh tl th : ℚ) (b : Br) (h : brOK sl sh tl th b = true) :
    0 ≤ b.y.y1 ∧ 0 ≤ b.y.y2 ∧ 0 ≤ b.y.y3 ∧ 0 ≤ b.y.y4 ∧ 0 ≤ b.y.y5 ∧ 0 ≤ b.y.y6 ∧
      realBound P M BM DE QL sl sh tl th b.sp b.be b.y ≤ 0 := by
  obtain ⟨sp, be, dl, y⟩ := b
  unfold brOK at h
  obtain ⟨h1, h2, h3, h4, h5, h6, htt, hub⟩ := of_decide_eq_true h
  refine ⟨h1, h2, h3, h4, h5, h6, ?_⟩
  have hmu : (0 : ℝ) ≤ ((MU : ℚ) : ℝ) := by exact_mod_cast MU_nonneg
  have httR : (0 : ℝ) ≤ (tl : ℝ) * (th : ℝ) := by exact_mod_cast htt
  have hq : ((QLLO : ℚ) : ℝ) * ((tl : ℝ) * (th : ℝ)) ≤ QL * ((tl : ℝ) * (th : ℝ)) :=
    mul_le_mul_of_nonneg_right hQL httR
  have hq2 : ((MU : ℚ) : ℝ) * (((QLLO : ℚ) : ℝ) * ((tl : ℝ) * (th : ℝ))) ≤ ((MU : ℚ) : ℝ) * (QL * ((tl : ℝ) * (th : ℝ))) :=
    mul_le_mul_of_nonneg_left hq hmu
  have hd2 : ((MU : ℚ) : ℝ) * ((DELO : ℚ) : ℝ) ≤ ((MU : ℚ) : ℝ) * DE := mul_le_mul_of_nonneg_left hDE hmu
  have hubR : ((ub sl sh tl th ⟨sp, be, dl, y⟩ : ℚ) : ℝ) ≤ 0 := by exact_mod_cast hub
  unfold ub at hubR
  unfold realBound
  cases sp <;> cases be <;> simp at hubR ⊢ <;> first | linarith | (norm_num at hubR ⊢; linarith) | nlinarith [hq2, hd2, hP, hM, hBM]

theorem n8_abc (P M BM DE QL m : ℝ) (hP : ((PLO : ℚ) : ℝ) ≤ P) (hM : M ≤ ((MHI : ℚ) : ℝ))
    (hBM : BM ≤ ((BMHI : ℚ) : ℝ)) (hDE : ((DELO : ℚ) : ℝ) ≤ DE) (hQL : ((QLLO : ℚ) : ℝ) ≤ QL)
    (hm : ((MLO : ℚ) : ℝ) ≤ m) :
    ((S0 : ℚ) : ℝ) ≤ m - ((EPS : ℚ) : ℝ) ∧
    ∀ s t : ℝ, ((S0 : ℚ) : ℝ) ≤ s → s ≤ 1 → 0 ≤ t → t ≤ 1 →
      ∃ sl sh tl th : ℚ, (sl : ℝ) ≤ s ∧ s ≤ (sh : ℝ) ∧ (tl : ℝ) ≤ t ∧ t ≤ (th : ℝ) ∧
        ∀ sp be dl : Bool, ∃ y : Y, 0 ≤ y.y1 ∧ 0 ≤ y.y2 ∧ 0 ≤ y.y3 ∧ 0 ≤ y.y4 ∧ 0 ≤ y.y5 ∧ 0 ≤ y.y6 ∧
          realBound P M BM DE QL sl sh tl th sp be y ≤ 0 := by
  have hok := data_ok
  unfold allOK at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hok
  obtain ⟨⟨⟨hS0, hlt⟩, hlast⟩, hstrips⟩ := hok
  refine ⟨?_, ?_⟩
  · have h0 : ((S0 : ℚ) : ℝ) ≤ ((MLO : ℚ) : ℝ) - ((EPS : ℚ) : ℝ) := by exact_mod_cast hS0
    linarith
  · intro s t hs0 hs1 ht0 ht1
    obtain ⟨e, he, hes1, hes2⟩ := cover strips _ s hlt hs0
      (by rw [hlast]; first | simpa using hs1 | exact le_trans hs1 (le_of_eq (by norm_num)))
    have hst := hstrips e he
    unfold stripOK at hst
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hst
    obtain ⟨⟨hlt2, hlast2⟩, hcells⟩ := hst
    obtain ⟨c, hc, hct1, hct2⟩ := cover e.2.2 _ t hlt2
      (by first | simpa using ht0 | exact le_trans (le_of_eq (by norm_num)) ht0)
      (by rw [hlast2]; first | simpa using ht1 | exact le_trans ht1 (le_of_eq (by norm_num)))
    refine ⟨e.1, e.2.1, c.1, c.2.1, hes1, hes2, hct1, hct2, ?_⟩
    intro sp be dl
    have hmem : (sp, be, dl) ∈ allTags := by
      cases sp <;> cases be <;> cases dl <;> simp [allTags]
    have hcell := hcells c hc
    unfold cellOK at hcell
    simp only [List.all_eq_true] at hcell
    have hany := hcell (sp, be, dl) hmem
    simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hany
    obtain ⟨b, -, ⟨hsp, hbe, -⟩, hbok⟩ := hany
    obtain ⟨y1, y2, y3, y4, y5, y6, hr⟩ := brOK_sound P M BM DE QL hP hM hBM hDE hQL _ _ _ _ b hbok
    rw [hsp, hbe] at hr
    exact ⟨b.y, y1, y2, y3, y4, y5, y6, hr⟩

end UCN8e369
#print axioms UCN8e369.n8_abc
