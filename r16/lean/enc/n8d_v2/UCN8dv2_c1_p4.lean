import UCBoxTable_e369

/-! N8 (d) v2, e369, chunk 1 part 4: branches 100..124 of chunk 1 (one declaration per branch). -/
set_option maxRecDepth 200000
namespace UCBoxe369

def brs_c1_b100 : Br :=
  ⟨true, true, true, [q 6852119284134461 17592186044416, q 0 1, q 7201429730232385 17592186044416, q 290268513753635 549755813888, q 0 1, q 1000 1, q 0 1], q 3958149491310269 4503599627370496, q 3602879701896397 18014398509481984, q 8106479329266893 36028797018963968,
   (.s (.s (.s (.s (.s (.s (.s (.s (.s (.s .t .t) .t) .t) .t) .t) .t) .t) (.s .t .t)) (.s (.s .t .t) (.s (.s .t .t) (.s (.s .t .t) (.s (.s .t .t) (.s (.s .t .t) (.s .t (.s .t .t)))))))) (.s (.s (.s (.s (.s (.s (.s (.s .t .t) (.s .t .t)) (.s .t .t)) (.s .t .t)) (.s .t .t)) (.s .t .t)) (.s .t .t)) (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t .t)))))))))))))))))))))))⟩

set_option maxHeartbeats 0 in
theorem n8d_ok_c1_b100 : chk (cfN8 brs_c1_b100) brs_c1_b100.sh table 0 1 = true := by decide +kernel

def brs_c1_b101 : Br :=
  ⟨true, true, false, [q 5752818131393777 17592186044416, q 0 1, q 6102128577491701 17592186044416, q 4855895282143673 8796093022208, q 0 1, q 1000 1, q 1000 1], q 3958149491310269 4503599627370496, q 3602879701896397 18014398509481984, q 8106479329266893 36028797018963968,
   (.s (.s (.s (.s (.s (.s (.s (.s (.s (.s .t .t) .t) .t) .t) .t) .t) .t) (.s (.s .t .t) (.s .t .t))) (.s (.s (.s .t .t) (.s .t .t)) (.s (.s .t (.s .t .t)) (.s (.s .t (.s .t .t)) (.s (.s .t (.s .t .t)) (.s (.s .t (.s .t .t)) (.s (.s .t .t) (.s (.s .t .t) (.s .t .t))))))))) (.s (.s (.s (.s (.s (.s (.s (.s (.s .t .t) (.s .t .t)) (.s (.s .t .t) .t)) (.s (.s .t .t) .t)) (.s (.s .t .t) .t)) (.s (.s .t .t) .t)) (.s (.s .t .t) .t)) (.s (.s .t .t) .t)) (.s (.s .t .t) (.s (.s .t .t) (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t .t))))))))))))))))))))))))))))))))))))))⟩

set_option maxHeartbeats 0 in
theorem n8d_ok_c1_b101 : chk (cfN8 brs_c1_b101) brs_c1_b101.sh table 0 1 = true := by decide +kernel

def brs_c1_b102 : Br :=
  ⟨false, false, true, [q 855007632532667 2199023255552, q 0 1, q 1797342876589815 4398046511104, q 4646634533927823 8796093022208, q 0 1, q 1000 1, q 0 1], q 3958149491310269 4503599627370496, q 3602879701896397 18014398509481984, q 8106479329266893 36028797018963968,
   (.s (.s (.s (.s (.s (.s (.s (.s (.s (.s .t .t) .t) .t) .t) .t) .t) .t) (.s .t .t)) (.s (.s .t .t) (.s (.s .t .t) (.s (.s .t .t) (.s (.s .t .t) (.s (.s .t .t) (.s .t (.s .t .t)))))))) (.s (.s (.s (.s (.s (.s (.s (.s .t .t) (.s .t .t)) (.s .t .t)) (.s .t .t)) (.s .t .t)) (.s .t .t)) (.s .t .t)) (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t .t)))))))))))))))))))))))⟩

set_option maxHeartbeats 0 in
theorem n8d_ok_c1_b102 : chk (cfN8 brs_c1_b102) brs_c1_b102.sh table 0 1 = true := by decide +kernel

def brs_c1_b103 : Br :=
  ⟨false, false, false, [q 1435189976880163 4398046511104, q 0 1, q 380629397101161 1099511627776, q 607279199501667 1099511627776, q 0 1, q 1000 1, q 1000 1], q 3958149491310269 4503599627370496, q 3602879701896397 18014398509481984, q 8106479329266893 36028797018963968,
   (.s (.s (.s (.s (.s (.s (.s (.s (.s (.s .t .t) .t) .t) .t) .t) .t) .t) (.s (.s .t .t) (.s .t .t))) (.s (.s (.s .t .t) (.s .t .t)) (.s (.s .t (.s .t .t)) (.s (.s .t (.s .t .t)) (.s (.s .t (.s .t .t)) (.s (.s .t (.s .t .t)) (.s (.s .t .t) (.s (.s .t .t) (.s .t .t))))))))) (.s (.s (.s (.s (.s (.s (.s (.s (.s .t .t) (.s .t .t)) (.s (.s .t .t) .t)) (.s (.s .t .t) .t)) (.s (.s .t .t) .t)) (.s (.s .t .t) .t)) (.s (.s .t .t) .t)) (.s (.s .t .t) .t)) (.s (.s .t .t) (.s (.s .t .t) (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t .t))))))))))))))))))))))))))))))))))))))⟩

set_option maxHeartbeats 0 in
theorem n8d_ok_c1_b103 : chk (cfN8 brs_c1_b103) brs_c1_b103.sh table 0 1 = true := by decide +kernel

def brs_c1_b104 : Br :=
  ⟨false, true, true, [q 428135475898133 1099511627776, q 0 1, q 1799869515117013 4398046511104, q 4642972258513033 8796093022208, q 0 1, q 1000 1, q 0 1], q 3958149491310269 4503599627370496, q 3602879701896397 18014398509481984, q 8106479329266893 36028797018963968,
   (.s (.s (.s (.s (.s (.s (.s (.s (.s (.s .t .t) .t) .t) .t) .t) .t) .t) (.s .t .t)) (.s (.s .t .t) (.s (.s .t .t) (.s (.s .t .t) (.s (.s .t .t) (.s (.s .t .t) (.s .t (.s .t .t)))))))) (.s (.s (.s (.s (.s (.s (.s (.s .t .t) (.s .t .t)) (.s .t .t)) (.s .t .t)) (.s .t .t)) (.s .t .t)) (.s .t .t)) (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t .t)))))))))))))))))))))))⟩

set_option maxHeartbeats 0 in
theorem n8d_ok_c1_b104 : chk (cfN8 brs_c1_b104) brs_c1_b104.sh table 0 1 = true := by decide +kernel

def brs_c1_b105 : Br :=
  ⟨false, true, false, [q 5750866461600705 17592186044416, q 0 1, q 6100176907698629 17592186044416, q 4854571320606281 8796093022208, q 0 1, q 1000 1, q 1000 1], q 3958149491310269 4503599627370496, q 3602879701896397 18014398509481984, q 8106479329266893 36028797018963968,
   (.s (.s (.s (.s (.s (.s (.s (.s (.s (.s .t .t) .t) .t) .t) .t) .t) .t) (.s (.s .t .t) (.s .t .t))) (.s (.s (.s .t .t) (.s .t .t)) (.s (.s .t (.s .t .t)) (.s (.s .t (.s .t .t)) (.s (.s .t (.s .t .t)) (.s (.s .t (.s .t .t)) (.s (.s .t .t) (.s (.s .t .t) (.s .t .t))))))))) (.s (.s (.s (.s (.s (.s (.s (.s (.s .t .t) (.s .t .t)) (.s (.s .t .t) .t)) (.s (.s .t .t) .t)) (.s (.s .t .t) .t)) (.s (.s .t .t) .t)) (.s (.s .t .t) .t)) (.s (.s .t .t) .t)) (.s (.s .t .t) (.s (.s .t .t) (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t .t))))))))))))))))))))))))))))))))))))))⟩

set_option maxHeartbeats 0 in
theorem n8d_ok_c1_b105 : chk (cfN8 brs_c1_b105) brs_c1_b105.sh table 0 1 = true := by decide +kernel

def brs_c1_b106 : Br :=
  ⟨true, false, true, [q 719323511884577 2199023255552, q 0 1, q 1525974635293635 4398046511104, q 1239508456931239 2199023255552, q 0 1, q 1000 1, q 0 1], q 3958149491310269 4503599627370496, q 6305039478318695 36028797018963968, q 3602879701896397 18014398509481984,
   (.s (.s (.s (.s (.s (.s (.s (.s (.s (.s .t .t) .t) .t) .t) .t) .t) .t) (.s .t .t)) (.s (.s .t (.s .t .t)) (.s (.s .t (.s .t (.s .t .t))) (.s (.s (.s .t (.s .t .t)) (.s (.s (.s .t .t) (.s .t .t)) (.s (.s .t .t) .t))) (.s (.s (.s .t .t) .t) .t))))) (.s (.s (.s (.s (.s .t .t) .t) .t) (.s .t .t)) (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t .t)))))))))))))))))))))))⟩

set_option maxHeartbeats 0 in
theorem n8d_ok_c1_b106 : chk (cfN8 brs_c1_b106) brs_c1_b106.sh table 0 1 = true := by decide +kernel

def brs_c1_b107 : Br :=
  ⟨true, false, false, [q 4621425338224411 17592186044416, q 0 1, q 4970735784322335 17592186044416, q 161848141971167 274877906944, q 0 1, q 1000 1, q 1000 1], q 3958149491310269 4503599627370496, q 6305039478318695 36028797018963968, q 3602879701896397 18014398509481984,
   (.s (.s (.s (.s (.s (.s (.s (.s (.s (.s .t .t) .t) .t) .t) .t) .t) (.s .t .t)) (.s (.s .t .t) (.s .t .t))) (.s (.s (.s .t .t) (.s .t (.s .t .t))) (.s (.s (.s .t .t) (.s (.s .t .t) (.s .t (.s .t .t)))) (.s (.s (.s (.s .t .t) (.s (.s .t .t) (.s .t .t))) (.s (.s (.s (.s .t .t) (.s .t .t)) (.s (.s .t .t) (.s .t .t))) (.s (.s (.s .t .t) (.s .t .t)) (.s .t .t)))) (.s (.s (.s (.s .t .t) .t) (.s .t .t)) (.s .t .t)))))) (.s (.s (.s (.s (.s (.s .t .t) .t) (.s .t .t)) (.s .t .t)) (.s (.s .t .t) .t)) (.s (.s .t .t) (.s (.s .t .t) (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t .t))))))))))))))))))))))))))))))))))))))⟩

set_option maxHeartbeats 0 in
theorem n8d_ok_c1_b107 : chk (cfN8 brs_c1_b107) brs_c1_b107.sh table 0 1 = true := by decide +kernel

def brs_c1_b108 : Br :=
  ⟨true, true, true, [q 5764355120543853 17592186044416, q 0 1, q 6113665566641777 17592186044416, q 4954469451345155 8796093022208, q 0 1, q 1000 1, q 0 1], q 3958149491310269 4503599627370496, q 6305039478318695 36028797018963968, q 3602879701896397 18014398509481984,
   (.s (.s (.s (.s (.s (.s (.s (.s (.s (.s .t .t) .t) .t) .t) .t) .t) .t) (.s .t .t)) (.s (.s .t (.s .t .t)) (.s (.s .t (.s .t (.s .t .t))) (.s (.s (.s .t (.s .t .t)) (.s (.s (.s .t .t) (.s .t .t)) (.s (.s .t .t) .t))) (.s (.s (.s .t .t) .t) .t))))) (.s (.s (.s (.s (.s .t .t) .t) .t) (.s .t .t)) (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t .t)))))))))))))))))))))))⟩

set_option maxHeartbeats 0 in
theorem n8d_ok_c1_b108 : chk (cfN8 brs_c1_b108) brs_c1_b108.sh table 0 1 = true := by decide +kernel

def brs_c1_b109 : Br :=
  ⟨true, true, false, [q 4631192363691649 17592186044416, q 0 1, q 4980502809789573 17592186044416, q 646947020837193 1099511627776, q 0 1, q 1000 1, q 1000 1], q 3958149491310269 4503599627370496, q 6305039478318695 36028797018963968, q 3602879701896397 18014398509481984,
   (.s (.s (.s (.s (.s (.s (.s (.s (.s (.s .t .t) .t) .t) .t) .t) .t) (.s .t .t)) (.s (.s .t .t) (.s .t .t))) (.s (.s (.s .t .t) (.s .t (.s .t .t))) (.s (.s (.s .t .t) (.s (.s .t .t) (.s .t (.s .t .t)))) (.s (.s (.s (.s .t .t) (.s (.s .t .t) (.s .t .t))) (.s (.s (.s (.s .t .t) (.s .t .t)) (.s (.s .t .t) (.s .t .t))) (.s (.s (.s .t .t) (.s .t .t)) (.s .t .t)))) (.s (.s (.s (.s .t .t) .t) (.s .t .t)) (.s .t .t)))))) (.s (.s (.s (.s (.s (.s .t .t) .t) (.s .t .t)) (.s .t .t)) (.s (.s .t .t) .t)) (.s (.s .t .t) (.s (.s .t .t) (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t .t))))))))))))))))))))))))))))))))))))))⟩

set_option maxHeartbeats 0 in
theorem n8d_ok_c1_b109 : chk (cfN8 brs_c1_b109) brs_c1_b109.sh table 0 1 = true := by decide +kernel

def brs_c1_b110 : Br :=
  ⟨false, false, true, [q 2876473260236491 8796093022208, q 0 1, q 3051128483285453 8796093022208, q 2478310702583785 4398046511104, q 0 1, q 1000 1, q 0 1], q 3958149491310269 4503599627370496, q 6305039478318695 36028797018963968, q 3602879701896397 18014398509481984,
   (.s (.s (.s (.s (.s (.s (.s (.s (.s (.s .t .t) .t) .t) .t) .t) .t) .t) (.s .t .t)) (.s (.s .t (.s .t .t)) (.s (.s .t (.s .t (.s .t .t))) (.s (.s (.s .t (.s .t .t)) (.s (.s (.s .t .t) (.s .t .t)) (.s (.s .t .t) .t))) (.s (.s (.s .t .t) .t) .t))))) (.s (.s (.s (.s (.s .t .t) .t) .t) (.s .t .t)) (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t .t)))))))))))))))))))))))⟩

set_option maxHeartbeats 0 in
theorem n8d_ok_c1_b110 : chk (cfN8 brs_c1_b110) brs_c1_b110.sh table 0 1 = true := by decide +kernel

def brs_c1_b111 : Br :=
  ⟨false, false, false, [q 2309891881807767 8796093022208, q 0 1, q 2484547104856729 8796093022208, q 5177728120521547 8796093022208, q 0 1, q 1000 1, q 1000 1], q 3958149491310269 4503599627370496, q 6305039478318695 36028797018963968, q 3602879701896397 18014398509481984,
   (.s (.s (.s (.s (.s (.s (.s (.s (.s (.s .t .t) .t) .t) .t) .t) .t) (.s .t .t)) (.s (.s .t .t) (.s .t .t))) (.s (.s (.s .t .t) (.s .t (.s .t .t))) (.s (.s (.s .t .t) (.s (.s .t .t) (.s .t (.s .t .t)))) (.s (.s (.s (.s .t .t) (.s (.s .t .t) (.s .t .t))) (.s (.s (.s (.s .t .t) (.s .t .t)) (.s (.s .t .t) (.s .t .t))) (.s (.s (.s .t .t) (.s .t .t)) (.s .t .t)))) (.s (.s (.s (.s .t .t) .t) (.s .t .t)) (.s .t .t)))))) (.s (.s (.s (.s (.s (.s .t .t) .t) (.s .t .t)) (.s .t .t)) (.s (.s .t .t) .t)) (.s (.s .t .t) (.s (.s .t .t) (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t .t))))))))))))))))))))))))))))))))))))))⟩

set_option maxHeartbeats 0 in
theorem n8d_ok_c1_b111 : chk (cfN8 brs_c1_b111) brs_c1_b111.sh table 0 1 = true := by decide +kernel

def brs_c1_b112 : Br :=
  ⟨false, true, true, [q 5762713545934975 17592186044416, q 0 1, q 6112023992032899 17592186044416, q 2476528514394679 4398046511104, q 0 1, q 1000 1, q 0 1], q 3958149491310269 4503599627370496, q 6305039478318695 36028797018963968, q 3602879701896397 18014398509481984,
   (.s (.s (.s (.s (.s (.s (.s (.s (.s (.s .t .t) .t) .t) .t) .t) .t) .t) (.s .t .t)) (.s (.s .t (.s .t .t)) (.s (.s .t (.s .t (.s .t .t))) (.s (.s (.s .t (.s .t .t)) (.s (.s (.s .t .t) (.s .t .t)) (.s (.s .t .t) .t))) (.s (.s (.s .t .t) .t) .t))))) (.s (.s (.s (.s (.s .t .t) .t) .t) (.s .t .t)) (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t .t)))))))))))))))))))))))⟩

set_option maxHeartbeats 0 in
theorem n8d_ok_c1_b112 : chk (cfN8 brs_c1_b112) brs_c1_b112.sh table 0 1 = true := by decide +kernel

def brs_c1_b113 : Br :=
  ⟨false, true, false, [q 1157387697270693 4398046511104, q 0 1, q 622357654397587 2199023255552, q 2587081872070873 4398046511104, q 0 1, q 1000 1, q 1000 1], q 3958149491310269 4503599627370496, q 6305039478318695 36028797018963968, q 3602879701896397 18014398509481984,
   (.s (.s (.s (.s (.s (.s (.s (.s (.s (.s .t .t) .t) .t) .t) .t) .t) (.s .t .t)) (.s (.s .t .t) (.s .t .t))) (.s (.s (.s .t .t) (.s .t (.s .t .t))) (.s (.s (.s .t .t) (.s (.s .t .t) (.s .t (.s .t .t)))) (.s (.s (.s (.s .t .t) (.s (.s .t .t) (.s .t .t))) (.s (.s (.s (.s .t .t) (.s .t .t)) (.s (.s .t .t) (.s .t .t))) (.s (.s (.s .t .t) (.s .t .t)) (.s .t .t)))) (.s (.s (.s (.s .t .t) .t) (.s .t .t)) (.s .t .t)))))) (.s (.s (.s (.s (.s (.s .t .t) .t) (.s .t .t)) (.s .t .t)) (.s (.s .t .t) .t)) (.s (.s .t .t) (.s (.s .t .t) (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t .t))))))))))))))))))))))))))))))))))))))⟩

set_option maxHeartbeats 0 in
theorem n8d_ok_c1_b113 : chk (cfN8 brs_c1_b113) brs_c1_b113.sh table 0 1 = true := by decide +kernel

def brs_c1_b114 : Br :=
  ⟨true, false, true, [q 4712315713758715 17592186044416, q 0 1, q 5061626159856639 17592186044416, q 5294849967672113 8796093022208, q 0 1, q 1000 1, q 0 1], q 3958149491310269 4503599627370496, q 1351079888211149 9007199254740992, q 6305039478318695 36028797018963968,
   (.s (.s (.s (.s (.s (.s (.s (.s (.s (.s .t .t) .t) .t) .t) .t) .t) .t) (.s .t .t)) (.s (.s (.s .t .t) (.s .t (.s .t .t))) (.s (.s (.s (.s .t .t) (.s .t (.s .t .t))) (.s (.s (.s (.s .t .t) (.s (.s .t .t) (.s .t .t))) (.s (.s .t .t) (.s .t .t))) (.s (.s .t .t) .t))) (.s (.s (.s .t .t) .t) .t)))) (.s (.s (.s (.s .t .t) .t) .t) (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t .t))))))))))))))))))))))⟩

set_option maxHeartbeats 0 in
theorem n8d_ok_c1_b114 : chk (cfN8 brs_c1_b114) brs_c1_b114.sh table 0 1 = true := by decide +kernel

def brs_c1_b115 : Br :=
  ⟨true, false, false, [q 7207778376682615 35184372088832, q 0 1, q 7906399268878463 35184372088832, q 2753867648011617 4398046511104, q 0 1, q 1000 1, q 1000 1], q 3958149491310269 4503599627370496, q 1351079888211149 9007199254740992, q 6305039478318695 36028797018963968,
   (.s (.s (.s (.s (.s (.s (.s (.s (.s (.s .t .t) .t) .t) .t) .t) .t) (.s .t .t)) (.s (.s .t .t) (.s .t .t))) (.s (.s (.s .t (.s .t .t)) (.s (.s .t .t) (.s .t (.s .t .t)))) (.s (.s (.s (.s .t (.s .t .t)) (.s (.s .t .t) (.s (.s .t .t) (.s .t .t)))) (.s (.s (.s (.s (.s .t .t) (.s .t .t)) (.s (.s .t .t) (.s .t .t))) (.s (.s (.s .t .t) (.s .t .t)) (.s .t .t))) (.s (.s (.s .t .t) .t) (.s .t .t)))) (.s (.s (.s .t .t) (.s .t .t)) (.s .t .t))))) (.s (.s (.s (.s (.s .t .t) .t) (.s .t .t)) (.s .t .t)) (.s (.s .t .t) (.s (.s .t .t) (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t .t))))))))))))))))))))))))))))))))))))))⟩

set_option maxHeartbeats 0 in
theorem n8d_ok_c1_b115 : chk (cfN8 brs_c1_b115) brs_c1_b115.sh table 0 1 = true := by decide +kernel

def brs_c1_b116 : Br :=
  ⟨true, true, true, [q 4721372551244553 17592186044416, q 0 1, q 5070682997342477 17592186044416, q 5291516655076389 8796093022208, q 0 1, q 1000 1, q 0 1], q 3958149491310269 4503599627370496, q 1351079888211149 9007199254740992, q 6305039478318695 36028797018963968,
   (.s (.s (.s (.s (.s (.s (.s (.s (.s (.s .t .t) .t) .t) .t) .t) .t) .t) (.s .t .t)) (.s (.s (.s .t .t) (.s .t (.s .t .t))) (.s (.s (.s (.s .t .t) (.s .t (.s .t .t))) (.s (.s (.s (.s .t .t) (.s (.s .t .t) (.s .t .t))) (.s (.s .t .t) (.s .t .t))) (.s (.s .t .t) .t))) (.s (.s (.s .t .t) .t) .t)))) (.s (.s (.s (.s .t .t) .t) .t) (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t .t))))))))))))))))))))))⟩

set_option maxHeartbeats 0 in
theorem n8d_ok_c1_b116 : chk (cfN8 brs_c1_b116) brs_c1_b116.sh table 0 1 = true := by decide +kernel

def brs_c1_b117 : Br :=
  ⟨true, true, false, [q 14113070413369 68719476736, q 0 1, q 990564117980097 4398046511104, q 2752200991714565 4398046511104, q 0 1, q 1000 1, q 1000 1], q 3958149491310269 4503599627370496, q 1351079888211149 9007199254740992, q 6305039478318695 36028797018963968,
   (.s (.s (.s (.s (.s (.s (.s (.s (.s (.s .t .t) .t) .t) .t) .t) .t) (.s .t .t)) (.s (.s .t .t) (.s .t .t))) (.s (.s (.s .t (.s .t .t)) (.s (.s .t .t) (.s .t (.s .t .t)))) (.s (.s (.s (.s .t (.s .t .t)) (.s (.s .t .t) (.s (.s .t .t) (.s .t .t)))) (.s (.s (.s (.s (.s .t .t) (.s .t .t)) (.s (.s .t .t) (.s .t .t))) (.s (.s (.s .t .t) (.s .t .t)) (.s .t .t))) (.s (.s (.s .t .t) .t) (.s .t .t)))) (.s (.s (.s .t .t) (.s .t .t)) (.s .t .t))))) (.s (.s (.s (.s (.s .t .t) .t) (.s .t .t)) (.s .t .t)) (.s (.s .t .t) (.s (.s .t .t) (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t .t))))))))))))))))))))))))))))))))))))))⟩

set_option maxHeartbeats 0 in
theorem n8d_ok_c1_b117 : chk (cfN8 brs_c1_b117) brs_c1_b117.sh table 0 1 = true := by decide +kernel

def brs_c1_b118 : Br :=
  ⟨false, false, true, [q 4710971442130731 17592186044416, q 0 1, q 5060281888228655 17592186044416, q 5293341439416235 8796093022208, q 0 1, q 1000 1, q 0 1], q 3958149491310269 4503599627370496, q 1351079888211149 9007199254740992, q 6305039478318695 36028797018963968,
   (.s (.s (.s (.s (.s (.s (.s (.s (.s (.s .t .t) .t) .t) .t) .t) .t) .t) (.s .t .t)) (.s (.s (.s .t .t) (.s .t (.s .t .t))) (.s (.s (.s (.s .t .t) (.s .t (.s .t .t))) (.s (.s (.s (.s .t .t) (.s (.s .t .t) (.s .t .t))) (.s (.s .t .t) (.s .t .t))) (.s (.s .t .t) .t))) (.s (.s (.s .t .t) .t) .t)))) (.s (.s (.s (.s .t .t) .t) .t) (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t .t))))))))))))))))))))))⟩

set_option maxHeartbeats 0 in
theorem n8d_ok_c1_b118 : chk (cfN8 brs_c1_b118) brs_c1_b118.sh table 0 1 = true := by decide +kernel

def brs_c1_b119 : Br :=
  ⟨false, false, false, [q 7205089833426645 35184372088832, q 0 1, q 7903710725622493 35184372088832, q 2753113383883679 4398046511104, q 0 1, q 1000 1, q 1000 1], q 3958149491310269 4503599627370496, q 1351079888211149 9007199254740992, q 6305039478318695 36028797018963968,
   (.s (.s (.s (.s (.s (.s (.s (.s (.s (.s .t .t) .t) .t) .t) .t) .t) (.s .t .t)) (.s (.s .t .t) (.s .t .t))) (.s (.s (.s .t (.s .t .t)) (.s (.s .t .t) (.s .t (.s .t .t)))) (.s (.s (.s (.s .t (.s .t .t)) (.s (.s .t .t) (.s (.s .t .t) (.s .t .t)))) (.s (.s (.s (.s (.s .t .t) (.s .t .t)) (.s (.s .t .t) (.s .t .t))) (.s (.s (.s .t .t) (.s .t .t)) (.s .t .t))) (.s (.s (.s .t .t) .t) (.s .t .t)))) (.s (.s (.s .t .t) (.s .t .t)) (.s .t .t))))) (.s (.s (.s (.s (.s .t .t) .t) (.s .t .t)) (.s .t .t)) (.s (.s .t .t) (.s (.s .t .t) (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t .t))))))))))))))))))))))))))))))))))))))⟩

set_option maxHeartbeats 0 in
theorem n8d_ok_c1_b119 : chk (cfN8 brs_c1_b119) brs_c1_b119.sh table 0 1 = true := by decide +kernel

def brs_c1_b120 : Br :=
  ⟨false, true, true, [q 4720028279611887 17592186044416, q 0 1, q 5069338725709811 17592186044416, q 1322502031705533 2199023255552, q 0 1, q 1000 1, q 0 1], q 3958149491310269 4503599627370496, q 1351079888211149 9007199254740992, q 6305039478318695 36028797018963968,
   (.s (.s (.s (.s (.s (.s (.s (.s (.s (.s .t .t) .t) .t) .t) .t) .t) .t) (.s .t .t)) (.s (.s (.s .t .t) (.s .t (.s .t .t))) (.s (.s (.s (.s .t .t) (.s .t (.s .t .t))) (.s (.s (.s (.s .t .t) (.s (.s .t .t) (.s .t .t))) (.s (.s .t .t) (.s .t .t))) (.s (.s .t .t) .t))) (.s (.s (.s .t .t) .t) .t)))) (.s (.s (.s (.s .t .t) .t) .t) (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t .t))))))))))))))))))))))⟩

set_option maxHeartbeats 0 in
theorem n8d_ok_c1_b120 : chk (cfN8 brs_c1_b120) brs_c1_b120.sh table 0 1 = true := by decide +kernel

def brs_c1_b121 : Br :=
  ⟨false, true, false, [q 3611601754194479 17592186044416, q 0 1, q 3960912200292403 17592186044416, q 2751446727586627 4398046511104, q 0 1, q 1000 1, q 1000 1], q 3958149491310269 4503599627370496, q 1351079888211149 9007199254740992, q 6305039478318695 36028797018963968,
   (.s (.s (.s (.s (.s (.s (.s (.s (.s (.s .t .t) .t) .t) .t) .t) .t) (.s .t .t)) (.s (.s .t .t) (.s .t .t))) (.s (.s (.s .t (.s .t .t)) (.s (.s .t .t) (.s .t (.s .t .t)))) (.s (.s (.s (.s .t (.s .t .t)) (.s (.s .t .t) (.s (.s .t .t) (.s .t .t)))) (.s (.s (.s (.s (.s .t .t) (.s .t .t)) (.s (.s .t .t) (.s .t .t))) (.s (.s (.s .t .t) (.s .t .t)) (.s .t .t))) (.s (.s (.s .t .t) .t) (.s .t .t)))) (.s (.s (.s .t .t) (.s .t .t)) (.s .t .t))))) (.s (.s (.s (.s (.s .t .t) .t) (.s .t .t)) (.s .t .t)) (.s (.s .t .t) (.s (.s .t .t) (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t .t))))))))))))))))))))))))))))))))))))))⟩

set_option maxHeartbeats 0 in
theorem n8d_ok_c1_b121 : chk (cfN8 brs_c1_b121) brs_c1_b121.sh table 0 1 = true := by decide +kernel

def brs_c1_b122 : Br :=
  ⟨true, false, true, [q 7455111351233943 35184372088832, q 0 1, q 8153732243429791 35184372088832, q 2831042169459843 4398046511104, q 0 1, q 1000 1, q 0 1], q 3958149491310269 4503599627370496, q 1 8, q 1351079888211149 9007199254740992,
   (.s (.s (.s (.s (.s (.s (.s (.s (.s (.s .t .t) .t) .t) .t) .t) .t) .t) (.s .t (.s .t .t))) (.s (.s (.s .t (.s .t .t)) (.s (.s .t (.s .t .t)) (.s (.s (.s .t .t) (.s (.s .t .t) (.s .t (.s .t .t)))) (.s (.s (.s (.s .t .t) (.s .t .t)) (.s .t .t)) (.s (.s .t .t) .t))))) (.s (.s (.s (.s .t .t) .t) (.s .t .t)) (.s .t .t)))) (.s (.s (.s .t .t) .t) (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t .t))))))))))))))))))))))⟩

set_option maxHeartbeats 0 in
theorem n8d_ok_c1_b122 : chk (cfN8 brs_c1_b122) brs_c1_b122.sh table 0 1 = true := by decide +kernel

def brs_c1_b123 : Br :=
  ⟨true, false, false, [q 5415753831449941 35184372088832, q 0 1, q 6114374723645789 35184372088832, q 5841522172360581 8796093022208, q 0 1, q 1000 1, q 1000 1], q 3958149491310269 4503599627370496, q 1 8, q 1351079888211149 9007199254740992,
   (.s (.s (.s (.s (.s (.s (.s (.s (.s (.s .t .t) .t) .t) .t) .t) (.s .t .t)) (.s .t .t)) (.s (.s .t .t) (.s (.s .t .t) (.s .t .t)))) (.s (.s (.s (.s .t .t) (.s .t (.s .t .t))) (.s (.s (.s .t .t) (.s (.s .t .t) (.s .t .t))) (.s (.s (.s .t (.s .t .t)) (.s (.s .t (.s .t .t)) (.s (.s .t .t) (.s .t .t)))) (.s (.s (.s (.s .t .t) (.s .t .t)) (.s (.s .t .t) (.s .t .t))) (.s (.s .t .t) (.s .t .t)))))) (.s (.s (.s (.s (.s .t .t) (.s .t .t)) (.s .t .t)) (.s (.s .t .t) .t)) (.s (.s .t .t) .t)))) (.s (.s (.s (.s .t .t) .t) (.s .t .t)) (.s (.s .t .t) (.s (.s .t .t) (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t .t))))))))))))))))))))))))))))))))))))))⟩

set_option maxHeartbeats 0 in
theorem n8d_ok_c1_b123 : chk (cfN8 brs_c1_b123) brs_c1_b123.sh table 0 1 = true := by decide +kernel

def brs_c1_b124 : Br :=
  ⟨true, true, true, [q 3735515696489813 17592186044416, q 0 1, q 4084826142587737 17592186044416, q 1414790586311599 2199023255552, q 0 1, q 1000 1, q 0 1], q 3958149491310269 4503599627370496, q 1 8, q 1351079888211149 9007199254740992,
   (.s (.s (.s (.s (.s (.s (.s (.s (.s (.s .t .t) .t) .t) .t) .t) .t) .t) (.s .t (.s .t .t))) (.s (.s (.s .t (.s .t .t)) (.s (.s .t (.s .t .t)) (.s (.s (.s .t .t) (.s (.s .t .t) (.s .t (.s .t .t)))) (.s (.s (.s (.s .t .t) (.s .t .t)) (.s .t .t)) (.s (.s .t .t) .t))))) (.s (.s (.s (.s .t .t) .t) (.s .t .t)) (.s .t .t)))) (.s (.s (.s .t .t) .t) (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t .t))))))))))))))))))))))⟩

set_option maxHeartbeats 0 in
theorem n8d_ok_c1_b124 : chk (cfN8 brs_c1_b124) brs_c1_b124.sh table 0 1 = true := by decide +kernel

end UCBoxe369
#print axioms UCBoxe369.n8d_ok_c1_b100
#print axioms UCBoxe369.n8d_ok_c1_b101
#print axioms UCBoxe369.n8d_ok_c1_b102
#print axioms UCBoxe369.n8d_ok_c1_b103
#print axioms UCBoxe369.n8d_ok_c1_b104
#print axioms UCBoxe369.n8d_ok_c1_b105
#print axioms UCBoxe369.n8d_ok_c1_b106
#print axioms UCBoxe369.n8d_ok_c1_b107
#print axioms UCBoxe369.n8d_ok_c1_b108
#print axioms UCBoxe369.n8d_ok_c1_b109
#print axioms UCBoxe369.n8d_ok_c1_b110
#print axioms UCBoxe369.n8d_ok_c1_b111
#print axioms UCBoxe369.n8d_ok_c1_b112
#print axioms UCBoxe369.n8d_ok_c1_b113
#print axioms UCBoxe369.n8d_ok_c1_b114
#print axioms UCBoxe369.n8d_ok_c1_b115
#print axioms UCBoxe369.n8d_ok_c1_b116
#print axioms UCBoxe369.n8d_ok_c1_b117
#print axioms UCBoxe369.n8d_ok_c1_b118
#print axioms UCBoxe369.n8d_ok_c1_b119
#print axioms UCBoxe369.n8d_ok_c1_b120
#print axioms UCBoxe369.n8d_ok_c1_b121
#print axioms UCBoxe369.n8d_ok_c1_b122
#print axioms UCBoxe369.n8d_ok_c1_b123
#print axioms UCBoxe369.n8d_ok_c1_b124
