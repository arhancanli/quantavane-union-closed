import UCBoxTable_e369

/-! N8 (d) v2, e369, chunk 0 part red: branches 3..3 of chunk 0 (one declaration per branch). RED CONTROL: planted y0 - 10^6 in branch 3; must FAIL. -/
set_option maxRecDepth 200000
namespace UCBoxe369

def brs_c0_b3 : Br :=
  ⟨true, true, false, [q (-999000) 1, q 0 1, q 5910655263884965 8796093022208, q 0 1, q 8825745140500815 17592186044416, q 0 1, q 1000 1], q 3958149491310269 4503599627370496, q 2195504818343117 2251799813685248, q 1 1,
   (.s (.s (.s (.s (.s (.s (.s (.s (.s (.s .t .t) .t) .t) .t) .t) .t) .t) .t) (.s .t .t)) (.s (.s (.s .t .t) (.s .t (.s .t .t))) (.s (.s (.s (.s .t .t) (.s .t (.s .t .t))) (.s (.s (.s .t (.s .t .t)) (.s (.s (.s .t .t) (.s .t (.s .t .t))) (.s (.s (.s .t (.s .t .t)) (.s (.s .t .t) (.s .t .t))) (.s (.s (.s .t .t) .t) (.s .t .t))))) (.s (.s (.s (.s .t .t) (.s .t .t)) (.s .t .t)) (.s .t .t)))) (.s (.s (.s (.s .t .t) .t) (.s .t .t)) (.s (.s .t .t) (.s (.s .t .t) (.s .t (.s .t (.s .t (.s .t .t))))))))))⟩

set_option maxHeartbeats 0 in
theorem n8d_ok_c0_b3 : chk (cfN8 brs_c0_b3) brs_c0_b3.sh table 0 1 = true := by decide +kernel

end UCBoxe369
#print axioms UCBoxe369.n8d_ok_c0_b3
