import UCBoxTable_e369

/-! N8 (d) v2, e369, chunk 1 part 0: branches 0..24 of chunk 1 (one declaration per branch). -/
set_option maxRecDepth 200000
namespace UCBoxe369

def brs_c1_b0 : Br :=
  ⟨false, true, true, [q 4310718899579519 4398046511104, q 0 1, q 1000 1, q 687023884064153 2199023255552, q 0 1, q 1000 1, q 0 1], q 3958149491310269 4503599627370496, q 4728779608739021 9007199254740992, q 2476979795053773 4503599627370496,
   (.s (.s (.s (.s (.s (.s (.s (.s (.s (.s .t .t) .t) .t) .t) .t) .t) .t) .t) .t) (.s (.s (.s .t .t) (.s (.s .t .t) (.s (.s .t .t) (.s (.s .t .t) (.s (.s .t .t) (.s (.s .t .t) (.s .t .t))))))) (.s (.s (.s (.s (.s (.s (.s .t .t) (.s .t .t)) (.s .t .t)) (.s .t .t)) (.s .t .t)) (.s .t .t)) (.s (.s .t .t) (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t .t)))))))))))))))))))))))))⟩

set_option maxHeartbeats 0 in
theorem n8d_ok_c1_b0 : chk (cfN8 brs_c1_b0) brs_c1_b0.sh table 0 1 = true := by decide +kernel

def brs_c1_b1 : Br :=
  ⟨false, true, false, [q 4310718899579519 4398046511104, q 0 1, q 1000 1, q 1369803187368887 4398046511104, q 0 1, q 1000 1, q 1000 1], q 3958149491310269 4503599627370496, q 4728779608739021 9007199254740992, q 2476979795053773 4503599627370496,
   (.s (.s (.s (.s (.s (.s (.s (.s (.s (.s .t .t) .t) .t) .t) .t) .t) .t) .t) (.s .t (.s .t .t))) (.s (.s (.s .t (.s .t .t)) (.s (.s .t (.s .t .t)) (.s (.s .t (.s .t .t)) (.s (.s (.s .t .t) (.s .t (.s .t .t))) (.s (.s (.s (.s .t .t) (.s .t .t)) (.s (.s .t .t) (.s .t .t))) (.s (.s (.s .t .t) .t) (.s .t .t))))))) (.s (.s (.s (.s (.s (.s .t .t) (.s .t .t)) (.s .t .t)) (.s .t .t)) (.s (.s .t .t) (.s .t .t))) (.s (.s (.s .t .t) (.s .t .t)) (.s (.s .t .t) (.s (.s .t .t) (.s (.s .t .t) (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t .t))))))))))))))))))))))))))))))))))))))⟩

set_option maxHeartbeats 0 in
theorem n8d_ok_c1_b1 : chk (cfN8 brs_c1_b1) brs_c1_b1.sh table 0 1 = true := by decide +kernel

def brs_c1_b2 : Br :=
  ⟨true, false, true, [q 4310718899579519 4398046511104, q 0 1, q 1000 1, q 1375694084791129 4398046511104, q 0 1, q 1000 1, q 0 1], q 3958149491310269 4503599627370496, q 1 2, q 4728779608739021 9007199254740992,
   (.s (.s (.s (.s (.s (.s (.s (.s (.s (.s .t .t) .t) .t) .t) .t) .t) .t) .t) .t) (.s (.s (.s .t .t) (.s (.s .t .t) (.s (.s .t .t) (.s (.s .t .t) (.s (.s .t .t) (.s (.s .t .t) (.s .t .t))))))) (.s (.s (.s (.s (.s (.s (.s .t .t) (.s .t .t)) (.s .t .t)) (.s .t .t)) (.s .t .t)) (.s .t .t)) (.s (.s .t .t) (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t .t)))))))))))))))))))))))))⟩

set_option maxHeartbeats 0 in
theorem n8d_ok_c1_b2 : chk (cfN8 brs_c1_b2) brs_c1_b2.sh table 0 1 = true := by decide +kernel

def brs_c1_b3 : Br :=
  ⟨true, false, false, [q 4310718899579519 4398046511104, q 0 1, q 1000 1, q 2742912174713203 8796093022208, q 0 1, q 1000 1, q 1000 1], q 3958149491310269 4503599627370496, q 1 2, q 4728779608739021 9007199254740992,
   (.s (.s (.s (.s (.s (.s (.s (.s (.s (.s .t .t) .t) .t) .t) .t) .t) .t) .t) (.s .t (.s .t .t))) (.s (.s (.s .t (.s .t .t)) (.s (.s .t (.s .t .t)) (.s (.s .t (.s .t .t)) (.s (.s (.s .t .t) (.s .t (.s .t .t))) (.s (.s (.s (.s .t .t) (.s .t .t)) (.s (.s .t .t) (.s .t .t))) (.s (.s (.s .t .t) .t) (.s .t .t))))))) (.s (.s (.s (.s (.s (.s .t .t) (.s .t .t)) (.s .t .t)) (.s .t .t)) (.s (.s .t .t) (.s .t .t))) (.s (.s (.s .t .t) (.s .t .t)) (.s (.s .t .t) (.s (.s .t .t) (.s (.s .t .t) (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t .t))))))))))))))))))))))))))))))))))))))⟩

set_option maxHeartbeats 0 in
theorem n8d_ok_c1_b3 : chk (cfN8 brs_c1_b3) brs_c1_b3.sh table 0 1 = true := by decide +kernel

def brs_c1_b4 : Br :=
  ⟨true, true, true, [q 4310718899579519 4398046511104, q 0 1, q 1000 1, q 2749305694098847 8796093022208, q 0 1, q 1000 1, q 0 1], q 3958149491310269 4503599627370496, q 1 2, q 4728779608739021 9007199254740992,
   (.s (.s (.s (.s (.s (.s (.s (.s (.s (.s .t .t) .t) .t) .t) .t) .t) .t) .t) .t) (.s (.s (.s .t .t) (.s (.s .t .t) (.s (.s .t .t) (.s (.s .t .t) (.s (.s .t .t) (.s (.s .t .t) (.s .t .t))))))) (.s (.s (.s (.s (.s (.s (.s .t .t) (.s .t .t)) (.s .t .t)) (.s .t .t)) (.s .t .t)) (.s .t .t)) (.s (.s .t .t) (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t .t)))))))))))))))))))))))))⟩

set_option maxHeartbeats 0 in
theorem n8d_ok_c1_b4 : chk (cfN8 brs_c1_b4) brs_c1_b4.sh table 0 1 = true := by decide +kernel

def brs_c1_b5 : Br :=
  ⟨true, true, false, [q 4310718899579519 4398046511104, q 0 1, q 1000 1, q 2740837492840779 8796093022208, q 0 1, q 1000 1, q 1000 1], q 3958149491310269 4503599627370496, q 1 2, q 4728779608739021 9007199254740992,
   (.s (.s (.s (.s (.s (.s (.s (.s (.s (.s .t .t) .t) .t) .t) .t) .t) .t) .t) (.s .t (.s .t .t))) (.s (.s (.s .t (.s .t .t)) (.s (.s .t (.s .t .t)) (.s (.s .t (.s .t .t)) (.s (.s (.s .t .t) (.s .t (.s .t .t))) (.s (.s (.s (.s .t .t) (.s .t .t)) (.s (.s .t .t) (.s .t .t))) (.s (.s (.s .t .t) .t) (.s .t .t))))))) (.s (.s (.s (.s (.s (.s .t .t) (.s .t .t)) (.s .t .t)) (.s .t .t)) (.s (.s .t .t) (.s .t .t))) (.s (.s (.s .t .t) (.s .t .t)) (.s (.s .t .t) (.s (.s .t .t) (.s (.s .t .t) (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t .t))))))))))))))))))))))))))))))))))))))⟩

set_option maxHeartbeats 0 in
theorem n8d_ok_c1_b5 : chk (cfN8 brs_c1_b5) brs_c1_b5.sh table 0 1 = true := by decide +kernel

def brs_c1_b6 : Br :=
  ⟨false, false, true, [q 4310718899579519 4398046511104, q 0 1, q 1000 1, q 5499969627306125 17592186044416, q 0 1, q 1000 1, q 0 1], q 3958149491310269 4503599627370496, q 1 2, q 4728779608739021 9007199254740992,
   (.s (.s (.s (.s (.s (.s (.s (.s (.s (.s .t .t) .t) .t) .t) .t) .t) .t) .t) .t) (.s (.s (.s .t .t) (.s (.s .t .t) (.s (.s .t .t) (.s (.s .t .t) (.s (.s .t .t) (.s (.s .t .t) (.s .t .t))))))) (.s (.s (.s (.s (.s (.s (.s .t .t) (.s .t .t)) (.s .t .t)) (.s .t .t)) (.s .t .t)) (.s .t .t)) (.s (.s .t .t) (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t .t)))))))))))))))))))))))))⟩

set_option maxHeartbeats 0 in
theorem n8d_ok_c1_b6 : chk (cfN8 brs_c1_b6) brs_c1_b6.sh table 0 1 = true := by decide +kernel

def brs_c1_b7 : Br :=
  ⟨false, false, false, [q 4310718899579519 4398046511104, q 0 1, q 1000 1, q 5354464189797 17179869184, q 0 1, q 1000 1, q 1000 1], q 3958149491310269 4503599627370496, q 1 2, q 4728779608739021 9007199254740992,
   (.s (.s (.s (.s (.s (.s (.s (.s (.s (.s .t .t) .t) .t) .t) .t) .t) .t) .t) (.s .t (.s .t .t))) (.s (.s (.s .t (.s .t .t)) (.s (.s .t (.s .t .t)) (.s (.s .t (.s .t .t)) (.s (.s (.s .t .t) (.s .t (.s .t .t))) (.s (.s (.s (.s .t .t) (.s .t .t)) (.s (.s .t .t) (.s .t .t))) (.s (.s (.s .t .t) .t) (.s .t .t))))))) (.s (.s (.s (.s (.s (.s .t .t) (.s .t .t)) (.s .t .t)) (.s .t .t)) (.s (.s .t .t) (.s .t .t))) (.s (.s (.s .t .t) (.s .t .t)) (.s (.s .t .t) (.s (.s .t .t) (.s (.s .t .t) (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t .t))))))))))))))))))))))))))))))))))))))⟩

set_option maxHeartbeats 0 in
theorem n8d_ok_c1_b7 : chk (cfN8 brs_c1_b7) brs_c1_b7.sh table 0 1 = true := by decide +kernel

def brs_c1_b8 : Br :=
  ⟨false, true, true, [q 4310718899579519 4398046511104, q 0 1, q 1000 1, q 343487785754393 1099511627776, q 0 1, q 1000 1, q 0 1], q 3958149491310269 4503599627370496, q 1 2, q 4728779608739021 9007199254740992,
   (.s (.s (.s (.s (.s (.s (.s (.s (.s (.s .t .t) .t) .t) .t) .t) .t) .t) .t) .t) (.s (.s (.s .t .t) (.s (.s .t .t) (.s (.s .t .t) (.s (.s .t .t) (.s (.s .t .t) (.s (.s .t .t) (.s .t .t))))))) (.s (.s (.s (.s (.s (.s (.s .t .t) (.s .t .t)) (.s .t .t)) (.s .t .t)) (.s .t .t)) (.s .t .t)) (.s (.s .t .t) (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t .t)))))))))))))))))))))))))⟩

set_option maxHeartbeats 0 in
theorem n8d_ok_c1_b8 : chk (cfN8 brs_c1_b8) brs_c1_b8.sh table 0 1 = true := by decide +kernel

def brs_c1_b9 : Br :=
  ⟨false, true, false, [q 4310718899579519 4398046511104, q 0 1, q 1000 1, q 2739410930849537 8796093022208, q 0 1, q 1000 1, q 1000 1], q 3958149491310269 4503599627370496, q 1 2, q 4728779608739021 9007199254740992,
   (.s (.s (.s (.s (.s (.s (.s (.s (.s (.s .t .t) .t) .t) .t) .t) .t) .t) .t) (.s .t (.s .t .t))) (.s (.s (.s .t (.s .t .t)) (.s (.s .t (.s .t .t)) (.s (.s .t (.s .t .t)) (.s (.s (.s .t .t) (.s .t (.s .t .t))) (.s (.s (.s (.s .t .t) (.s .t .t)) (.s (.s .t .t) (.s .t .t))) (.s (.s (.s .t .t) .t) (.s .t .t))))))) (.s (.s (.s (.s (.s (.s .t .t) (.s .t .t)) (.s .t .t)) (.s .t .t)) (.s (.s .t .t) (.s .t .t))) (.s (.s (.s .t .t) (.s .t .t)) (.s (.s .t .t) (.s (.s .t .t) (.s (.s .t .t) (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t .t))))))))))))))))))))))))))))))))))))))⟩

set_option maxHeartbeats 0 in
theorem n8d_ok_c1_b9 : chk (cfN8 brs_c1_b9) brs_c1_b9.sh table 0 1 = true := by decide +kernel

def brs_c1_b10 : Br :=
  ⟨true, false, true, [q 4310718899579519 4398046511104, q 0 1, q 1000 1, q 5502389807661019 17592186044416, q 0 1, q 1000 1, q 0 1], q 3958149491310269 4503599627370496, q 8556839292003943 18014398509481984, q 1 2,
   (.s (.s (.s (.s (.s (.s (.s (.s (.s (.s .t .t) .t) .t) .t) .t) .t) .t) .t) .t) (.s (.s (.s .t .t) (.s (.s .t .t) (.s (.s .t .t) (.s (.s .t .t) (.s (.s .t .t) (.s (.s .t .t) (.s .t .t))))))) (.s (.s (.s (.s (.s (.s (.s .t .t) (.s .t .t)) (.s .t .t)) (.s .t .t)) (.s .t .t)) (.s .t .t)) (.s (.s .t .t) (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t .t)))))))))))))))))))))))))⟩

set_option maxHeartbeats 0 in
theorem n8d_ok_c1_b10 : chk (cfN8 brs_c1_b10) brs_c1_b10.sh table 0 1 = true := by decide +kernel

def brs_c1_b11 : Br :=
  ⟨true, false, false, [q 4310718899579519 4398046511104, q 0 1, q 1000 1, q 1371358360664053 4398046511104, q 0 1, q 1000 1, q 1000 1], q 3958149491310269 4503599627370496, q 8556839292003943 18014398509481984, q 1 2,
   (.s (.s (.s (.s (.s (.s (.s (.s (.s (.s .t .t) .t) .t) .t) .t) .t) .t) .t) (.s .t (.s .t .t))) (.s (.s (.s .t (.s .t .t)) (.s (.s .t (.s .t .t)) (.s (.s .t (.s .t .t)) (.s (.s (.s .t .t) (.s .t (.s .t .t))) (.s (.s (.s (.s .t .t) (.s .t .t)) (.s (.s .t .t) (.s .t .t))) (.s (.s (.s .t .t) .t) (.s .t .t))))))) (.s (.s (.s (.s (.s (.s .t .t) (.s .t .t)) (.s .t .t)) (.s .t .t)) (.s (.s .t .t) (.s .t .t))) (.s (.s (.s .t .t) (.s .t .t)) (.s (.s .t .t) (.s (.s .t .t) (.s (.s .t .t) (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t .t))))))))))))))))))))))))))))))))))))))⟩

set_option maxHeartbeats 0 in
theorem n8d_ok_c1_b11 : chk (cfN8 brs_c1_b11) brs_c1_b11.sh table 0 1 = true := by decide +kernel

def brs_c1_b12 : Br :=
  ⟨true, true, true, [q 4310718899579519 4398046511104, q 0 1, q 1000 1, q 1374556213036963 4398046511104, q 0 1, q 1000 1, q 0 1], q 3958149491310269 4503599627370496, q 8556839292003943 18014398509481984, q 1 2,
   (.s (.s (.s (.s (.s (.s (.s (.s (.s (.s .t .t) .t) .t) .t) .t) .t) .t) .t) .t) (.s (.s (.s .t .t) (.s (.s .t .t) (.s (.s .t .t) (.s (.s .t .t) (.s (.s .t .t) (.s (.s .t .t) (.s .t .t))))))) (.s (.s (.s (.s (.s (.s (.s .t .t) (.s .t .t)) (.s .t .t)) (.s .t .t)) (.s .t .t)) (.s .t .t)) (.s (.s .t .t) (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t .t)))))))))))))))))))))))))⟩

set_option maxHeartbeats 0 in
theorem n8d_ok_c1_b12 : chk (cfN8 brs_c1_b12) brs_c1_b12.sh table 0 1 = true := by decide +kernel

def brs_c1_b13 : Br :=
  ⟨true, true, false, [q 4310718899579519 4398046511104, q 0 1, q 1000 1, q 5481284078911365 17592186044416, q 0 1, q 1000 1, q 1000 1], q 3958149491310269 4503599627370496, q 8556839292003943 18014398509481984, q 1 2,
   (.s (.s (.s (.s (.s (.s (.s (.s (.s (.s .t .t) .t) .t) .t) .t) .t) .t) .t) (.s .t (.s .t .t))) (.s (.s (.s .t (.s .t .t)) (.s (.s .t (.s .t .t)) (.s (.s .t (.s .t .t)) (.s (.s (.s .t .t) (.s .t (.s .t .t))) (.s (.s (.s (.s .t .t) (.s .t .t)) (.s (.s .t .t) (.s .t .t))) (.s (.s (.s .t .t) .t) (.s .t .t))))))) (.s (.s (.s (.s (.s (.s .t .t) (.s .t .t)) (.s .t .t)) (.s .t .t)) (.s (.s .t .t) (.s .t .t))) (.s (.s (.s .t .t) (.s .t .t)) (.s (.s .t .t) (.s (.s .t .t) (.s (.s .t .t) (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t .t))))))))))))))))))))))))))))))))))))))⟩

set_option maxHeartbeats 0 in
theorem n8d_ok_c1_b13 : chk (cfN8 brs_c1_b13) brs_c1_b13.sh table 0 1 = true := by decide +kernel

def brs_c1_b14 : Br :=
  ⟨false, false, true, [q 4310718899579519 4398046511104, q 0 1, q 1000 1, q 171861973070905 549755813888, q 0 1, q 1000 1, q 0 1], q 3958149491310269 4503599627370496, q 8556839292003943 18014398509481984, q 1 2,
   (.s (.s (.s (.s (.s (.s (.s (.s (.s (.s .t .t) .t) .t) .t) .t) .t) .t) .t) .t) (.s (.s (.s .t .t) (.s (.s .t .t) (.s (.s .t .t) (.s (.s .t .t) (.s (.s .t .t) (.s (.s .t .t) (.s .t .t))))))) (.s (.s (.s (.s (.s (.s (.s .t .t) (.s .t .t)) (.s .t .t)) (.s .t .t)) (.s .t .t)) (.s .t .t)) (.s (.s .t .t) (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t .t)))))))))))))))))))))))))⟩

set_option maxHeartbeats 0 in
theorem n8d_ok_c1_b14 : chk (cfN8 brs_c1_b14) brs_c1_b14.sh table 0 1 = true := by decide +kernel

def brs_c1_b15 : Br :=
  ⟨false, false, false, [q 4310718899579519 4398046511104, q 0 1, q 1000 1, q 5482580461590753 17592186044416, q 0 1, q 1000 1, q 1000 1], q 3958149491310269 4503599627370496, q 8556839292003943 18014398509481984, q 1 2,
   (.s (.s (.s (.s (.s (.s (.s (.s (.s (.s .t .t) .t) .t) .t) .t) .t) .t) .t) (.s .t (.s .t .t))) (.s (.s (.s .t (.s .t .t)) (.s (.s .t (.s .t .t)) (.s (.s .t (.s .t .t)) (.s (.s (.s .t .t) (.s .t (.s .t .t))) (.s (.s (.s (.s .t .t) (.s .t .t)) (.s (.s .t .t) (.s .t .t))) (.s (.s (.s .t .t) .t) (.s .t .t))))))) (.s (.s (.s (.s (.s (.s .t .t) (.s .t .t)) (.s .t .t)) (.s .t .t)) (.s (.s .t .t) (.s .t .t))) (.s (.s (.s .t .t) (.s .t .t)) (.s (.s .t .t) (.s (.s .t .t) (.s (.s .t .t) (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t .t))))))))))))))))))))))))))))))))))))))⟩

set_option maxHeartbeats 0 in
theorem n8d_ok_c1_b15 : chk (cfN8 brs_c1_b15) brs_c1_b15.sh table 0 1 = true := by decide +kernel

def brs_c1_b16 : Br :=
  ⟨false, true, true, [q 4310718899579519 4398046511104, q 0 1, q 1000 1, q 5495418083033127 17592186044416, q 0 1, q 1000 1, q 0 1], q 3958149491310269 4503599627370496, q 8556839292003943 18014398509481984, q 1 2,
   (.s (.s (.s (.s (.s (.s (.s (.s (.s (.s .t .t) .t) .t) .t) .t) .t) .t) .t) .t) (.s (.s (.s .t .t) (.s (.s .t .t) (.s (.s .t .t) (.s (.s .t .t) (.s (.s .t .t) (.s (.s .t .t) (.s .t .t))))))) (.s (.s (.s (.s (.s (.s (.s .t .t) (.s .t .t)) (.s .t .t)) (.s .t .t)) (.s .t .t)) (.s .t .t)) (.s (.s .t .t) (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t .t)))))))))))))))))))))))))⟩

set_option maxHeartbeats 0 in
theorem n8d_ok_c1_b16 : chk (cfN8 brs_c1_b16) brs_c1_b16.sh table 0 1 = true := by decide +kernel

def brs_c1_b17 : Br :=
  ⟨false, true, false, [q 4310718899579519 4398046511104, q 0 1, q 1000 1, q 5478430973922599 17592186044416, q 0 1, q 1000 1, q 1000 1], q 3958149491310269 4503599627370496, q 8556839292003943 18014398509481984, q 1 2,
   (.s (.s (.s (.s (.s (.s (.s (.s (.s (.s .t .t) .t) .t) .t) .t) .t) .t) .t) (.s .t (.s .t .t))) (.s (.s (.s .t (.s .t .t)) (.s (.s .t (.s .t .t)) (.s (.s .t (.s .t .t)) (.s (.s (.s .t .t) (.s .t (.s .t .t))) (.s (.s (.s (.s .t .t) (.s .t .t)) (.s (.s .t .t) (.s .t .t))) (.s (.s (.s .t .t) .t) (.s .t .t))))))) (.s (.s (.s (.s (.s (.s .t .t) (.s .t .t)) (.s .t .t)) (.s .t .t)) (.s (.s .t .t) (.s .t .t))) (.s (.s (.s .t .t) (.s .t .t)) (.s (.s .t .t) (.s (.s .t .t) (.s (.s .t .t) (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t .t))))))))))))))))))))))))))))))))))))))⟩

set_option maxHeartbeats 0 in
theorem n8d_ok_c1_b17 : chk (cfN8 brs_c1_b17) brs_c1_b17.sh table 0 1 = true := by decide +kernel

def brs_c1_b18 : Br :=
  ⟨true, false, true, [q 8537473026913477 8796093022208, q 0 1, q 8712128249962439 8796093022208, q 2772304161703069 8796093022208, q 0 1, q 1000 1, q 0 1], q 3958149491310269 4503599627370496, q 8106479329266893 18014398509481984, q 8556839292003943 18014398509481984,
   (.s (.s (.s (.s (.s (.s (.s (.s (.s (.s .t .t) .t) .t) .t) .t) .t) .t) .t) (.s .t .t)) (.s (.s (.s .t .t) (.s (.s .t .t) (.s (.s .t .t) (.s (.s .t .t) (.s (.s .t .t) (.s (.s .t .t) (.s .t .t))))))) (.s (.s (.s (.s (.s (.s (.s .t .t) .t) .t) (.s .t .t)) (.s .t .t)) (.s .t .t)) (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t .t)))))))))))))))))))))))))⟩

set_option maxHeartbeats 0 in
theorem n8d_ok_c1_b18 : chk (cfN8 brs_c1_b18) brs_c1_b18.sh table 0 1 = true := by decide +kernel

def brs_c1_b19 : Br :=
  ⟨true, false, false, [q 4310718899579519 4398046511104, q 0 1, q 1000 1, q 5485042535886019 17592186044416, q 0 1, q 1000 1, q 1000 1], q 3958149491310269 4503599627370496, q 8106479329266893 18014398509481984, q 8556839292003943 18014398509481984,
   (.s (.s (.s (.s (.s (.s (.s (.s (.s (.s .t .t) .t) .t) .t) .t) .t) .t) .t) (.s .t (.s .t .t))) (.s (.s (.s .t (.s .t .t)) (.s (.s .t (.s .t .t)) (.s (.s .t (.s .t .t)) (.s (.s (.s .t .t) (.s .t (.s .t .t))) (.s (.s (.s (.s .t .t) (.s .t .t)) (.s (.s .t .t) (.s .t .t))) (.s (.s (.s .t .t) .t) (.s .t .t))))))) (.s (.s (.s (.s (.s (.s .t .t) (.s .t .t)) (.s .t .t)) (.s .t .t)) (.s (.s .t .t) (.s .t .t))) (.s (.s (.s .t .t) (.s .t .t)) (.s (.s .t .t) (.s (.s .t .t) (.s (.s .t .t) (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t .t))))))))))))))))))))))))))))))))))))))⟩

set_option maxHeartbeats 0 in
theorem n8d_ok_c1_b19 : chk (cfN8 brs_c1_b19) brs_c1_b19.sh table 0 1 = true := by decide +kernel

def brs_c1_b20 : Br :=
  ⟨true, true, true, [q 8538169127037723 8796093022208, q 0 1, q 8712824350086685 8796093022208, q 2770045769058245 8796093022208, q 0 1, q 1000 1, q 0 1], q 3958149491310269 4503599627370496, q 8106479329266893 18014398509481984, q 8556839292003943 18014398509481984,
   (.s (.s (.s (.s (.s (.s (.s (.s (.s (.s .t .t) .t) .t) .t) .t) .t) .t) .t) (.s .t .t)) (.s (.s (.s .t .t) (.s (.s .t .t) (.s (.s .t .t) (.s (.s .t .t) (.s (.s .t .t) (.s (.s .t .t) (.s .t .t))))))) (.s (.s (.s (.s (.s (.s (.s .t .t) .t) .t) (.s .t .t)) (.s .t .t)) (.s .t .t)) (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t .t)))))))))))))))))))))))))⟩

set_option maxHeartbeats 0 in
theorem n8d_ok_c1_b20 : chk (cfN8 brs_c1_b20) brs_c1_b20.sh table 0 1 = true := by decide +kernel

def brs_c1_b21 : Br :=
  ⟨true, true, false, [q 4310718899579519 4398046511104, q 0 1, q 1000 1, q 685111646517647 2199023255552, q 0 1, q 1000 1, q 1000 1], q 3958149491310269 4503599627370496, q 8106479329266893 18014398509481984, q 8556839292003943 18014398509481984,
   (.s (.s (.s (.s (.s (.s (.s (.s (.s (.s .t .t) .t) .t) .t) .t) .t) .t) .t) (.s .t (.s .t .t))) (.s (.s (.s .t (.s .t .t)) (.s (.s .t (.s .t .t)) (.s (.s .t (.s .t .t)) (.s (.s (.s .t .t) (.s .t (.s .t .t))) (.s (.s (.s (.s .t .t) (.s .t .t)) (.s (.s .t .t) (.s .t .t))) (.s (.s (.s .t .t) .t) (.s .t .t))))))) (.s (.s (.s (.s (.s (.s .t .t) (.s .t .t)) (.s .t .t)) (.s .t .t)) (.s (.s .t .t) (.s .t .t))) (.s (.s (.s .t .t) (.s .t .t)) (.s (.s .t .t) (.s (.s .t .t) (.s (.s .t .t) (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t .t))))))))))))))))))))))))))))))))))))))⟩

set_option maxHeartbeats 0 in
theorem n8d_ok_c1_b21 : chk (cfN8 brs_c1_b21) brs_c1_b21.sh table 0 1 = true := by decide +kernel

def brs_c1_b22 : Br :=
  ⟨false, false, true, [q 4267520470785897 4398046511104, q 0 1, q 2177424041155189 2199023255552, q 43304917360007 137438953472, q 0 1, q 1000 1, q 0 1], q 3958149491310269 4503599627370496, q 8106479329266893 18014398509481984, q 8556839292003943 18014398509481984,
   (.s (.s (.s (.s (.s (.s (.s (.s (.s (.s .t .t) .t) .t) .t) .t) .t) .t) .t) (.s .t .t)) (.s (.s (.s .t .t) (.s (.s .t .t) (.s (.s .t .t) (.s (.s .t .t) (.s (.s .t .t) (.s (.s .t .t) (.s .t .t))))))) (.s (.s (.s (.s (.s (.s (.s .t .t) .t) .t) (.s .t .t)) (.s .t .t)) (.s .t .t)) (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t .t)))))))))))))))))))))))))⟩

set_option maxHeartbeats 0 in
theorem n8d_ok_c1_b22 : chk (cfN8 brs_c1_b22) brs_c1_b22.sh table 0 1 = true := by decide +kernel

def brs_c1_b23 : Br :=
  ⟨false, false, false, [q 4310718899579519 4398046511104, q 0 1, q 1000 1, q 5482189592829379 17592186044416, q 0 1, q 1000 1, q 1000 1], q 3958149491310269 4503599627370496, q 8106479329266893 18014398509481984, q 8556839292003943 18014398509481984,
   (.s (.s (.s (.s (.s (.s (.s (.s (.s (.s .t .t) .t) .t) .t) .t) .t) .t) .t) (.s .t (.s .t .t))) (.s (.s (.s .t (.s .t .t)) (.s (.s .t (.s .t .t)) (.s (.s .t (.s .t .t)) (.s (.s (.s .t .t) (.s .t (.s .t .t))) (.s (.s (.s (.s .t .t) (.s .t .t)) (.s (.s .t .t) (.s .t .t))) (.s (.s (.s .t .t) .t) (.s .t .t))))))) (.s (.s (.s (.s (.s (.s .t .t) (.s .t .t)) (.s .t .t)) (.s .t .t)) (.s (.s .t .t) (.s .t .t))) (.s (.s (.s .t .t) (.s .t .t)) (.s (.s .t .t) (.s (.s .t .t) (.s (.s .t .t) (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t .t))))))))))))))))))))))))))))))))))))))⟩

set_option maxHeartbeats 0 in
theorem n8d_ok_c1_b23 : chk (cfN8 brs_c1_b23) brs_c1_b23.sh table 0 1 = true := by decide +kernel

def brs_c1_b24 : Br :=
  ⟨false, true, true, [q 1066967130212005 1099511627776, q 0 1, q 4355196132372501 4398046511104, q 346157039799453 1099511627776, q 0 1, q 1000 1, q 0 1], q 3958149491310269 4503599627370496, q 8106479329266893 18014398509481984, q 8556839292003943 18014398509481984,
   (.s (.s (.s (.s (.s (.s (.s (.s (.s (.s .t .t) .t) .t) .t) .t) .t) .t) .t) (.s .t .t)) (.s (.s (.s .t .t) (.s (.s .t .t) (.s (.s .t .t) (.s (.s .t .t) (.s (.s .t .t) (.s (.s .t .t) (.s .t .t))))))) (.s (.s (.s (.s (.s (.s (.s .t .t) .t) .t) (.s .t .t)) (.s .t .t)) (.s .t .t)) (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t .t)))))))))))))))))))))))))⟩

set_option maxHeartbeats 0 in
theorem n8d_ok_c1_b24 : chk (cfN8 brs_c1_b24) brs_c1_b24.sh table 0 1 = true := by decide +kernel

end UCBoxe369
#print axioms UCBoxe369.n8d_ok_c1_b0
#print axioms UCBoxe369.n8d_ok_c1_b1
#print axioms UCBoxe369.n8d_ok_c1_b2
#print axioms UCBoxe369.n8d_ok_c1_b3
#print axioms UCBoxe369.n8d_ok_c1_b4
#print axioms UCBoxe369.n8d_ok_c1_b5
#print axioms UCBoxe369.n8d_ok_c1_b6
#print axioms UCBoxe369.n8d_ok_c1_b7
#print axioms UCBoxe369.n8d_ok_c1_b8
#print axioms UCBoxe369.n8d_ok_c1_b9
#print axioms UCBoxe369.n8d_ok_c1_b10
#print axioms UCBoxe369.n8d_ok_c1_b11
#print axioms UCBoxe369.n8d_ok_c1_b12
#print axioms UCBoxe369.n8d_ok_c1_b13
#print axioms UCBoxe369.n8d_ok_c1_b14
#print axioms UCBoxe369.n8d_ok_c1_b15
#print axioms UCBoxe369.n8d_ok_c1_b16
#print axioms UCBoxe369.n8d_ok_c1_b17
#print axioms UCBoxe369.n8d_ok_c1_b18
#print axioms UCBoxe369.n8d_ok_c1_b19
#print axioms UCBoxe369.n8d_ok_c1_b20
#print axioms UCBoxe369.n8d_ok_c1_b21
#print axioms UCBoxe369.n8d_ok_c1_b22
#print axioms UCBoxe369.n8d_ok_c1_b23
#print axioms UCBoxe369.n8d_ok_c1_b24
