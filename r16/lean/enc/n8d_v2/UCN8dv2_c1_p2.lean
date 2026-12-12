import UCBoxTable_e369

/-! N8 (d) v2, e369, chunk 1 part 2: branches 50..74 of chunk 1 (one declaration per branch). -/
set_option maxRecDepth 200000
namespace UCBoxe369

def brs_c1_b50 : Br :=
  ⟨true, false, true, [q 6640971324155513 8796093022208, q 0 1, q 6815626547204475 8796093022208, q 3315764142836047 8796093022208, q 0 1, q 1000 1, q 0 1], q 3958149491310269 4503599627370496, q 6305039478318695 18014398509481984, q 3 8,
   (.s (.s (.s (.s (.s (.s (.s (.s (.s (.s .t .t) .t) .t) .t) .t) .t) .t) .t) (.s .t .t)) (.s (.s (.s .t (.s .t .t)) (.s (.s (.s .t .t) (.s (.s .t (.s .t .t)) (.s (.s (.s .t .t) (.s .t .t)) (.s (.s .t .t) .t)))) (.s (.s (.s .t .t) .t) .t))) (.s (.s (.s .t .t) .t) (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t .t))))))))))))))))))))))))⟩

set_option maxHeartbeats 0 in
theorem n8d_ok_c1_b50 : chk (cfN8 brs_c1_b50) brs_c1_b50.sh table 0 1 = true := by decide +kernel

def brs_c1_b51 : Br :=
  ⟨true, false, false, [q 1641996173971881 2199023255552, q 0 1, q 3371319959468243 4398046511104, q 6677642064600905 17592186044416, q 0 1, q 1000 1, q 1000 1], q 3958149491310269 4503599627370496, q 6305039478318695 18014398509481984, q 3 8,
   (.s (.s (.s (.s (.s (.s (.s (.s (.s (.s .t .t) .t) .t) .t) .t) .t) .t) .t) (.s (.s .t .t) (.s .t .t))) (.s (.s (.s (.s .t .t) (.s .t (.s .t .t))) (.s (.s (.s .t (.s .t .t)) (.s (.s (.s .t .t) (.s .t (.s .t .t))) (.s (.s (.s (.s .t .t) (.s .t .t)) (.s (.s .t .t) (.s .t .t))) (.s (.s (.s .t .t) .t) (.s .t .t))))) (.s (.s (.s (.s .t .t) .t) (.s .t .t)) (.s .t .t)))) (.s (.s (.s (.s .t .t) .t) (.s .t .t)) (.s (.s .t .t) (.s (.s .t .t) (.s (.s .t .t) (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t .t))))))))))))))))))))))))))))))))))))))⟩

set_option maxHeartbeats 0 in
theorem n8d_ok_c1_b51 : chk (cfN8 brs_c1_b51) brs_c1_b51.sh table 0 1 = true := by decide +kernel

def brs_c1_b52 : Br :=
  ⟨true, true, true, [q 6644224364607767 8796093022208, q 0 1, q 6818879587656729 8796093022208, q 6625553559866171 17592186044416, q 0 1, q 1000 1, q 0 1], q 3958149491310269 4503599627370496, q 6305039478318695 18014398509481984, q 3 8,
   (.s (.s (.s (.s (.s (.s (.s (.s (.s (.s .t .t) .t) .t) .t) .t) .t) .t) .t) (.s .t .t)) (.s (.s (.s .t (.s .t .t)) (.s (.s (.s .t .t) (.s (.s .t (.s .t .t)) (.s (.s (.s .t .t) (.s .t .t)) (.s (.s .t .t) .t)))) (.s (.s (.s .t .t) .t) .t))) (.s (.s (.s .t .t) .t) (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t .t))))))))))))))))))))))))⟩

set_option maxHeartbeats 0 in
theorem n8d_ok_c1_b52 : chk (cfN8 brs_c1_b52) brs_c1_b52.sh table 0 1 = true := by decide +kernel

def brs_c1_b53 : Br :=
  ⟨true, true, false, [q 102675589630003 137438953472, q 0 1, q 3372946479684577 4398046511104, q 1667916834701909 4398046511104, q 0 1, q 1000 1, q 1000 1], q 3958149491310269 4503599627370496, q 6305039478318695 18014398509481984, q 3 8,
   (.s (.s (.s (.s (.s (.s (.s (.s (.s (.s .t .t) .t) .t) .t) .t) .t) .t) .t) (.s (.s .t .t) (.s .t .t))) (.s (.s (.s (.s .t .t) (.s .t (.s .t .t))) (.s (.s (.s .t (.s .t .t)) (.s (.s (.s .t .t) (.s .t (.s .t .t))) (.s (.s (.s (.s .t .t) (.s .t .t)) (.s (.s .t .t) (.s .t .t))) (.s (.s (.s .t .t) .t) (.s .t .t))))) (.s (.s (.s (.s .t .t) .t) (.s .t .t)) (.s .t .t)))) (.s (.s (.s (.s .t .t) .t) (.s .t .t)) (.s (.s .t .t) (.s (.s .t .t) (.s (.s .t .t) (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t .t))))))))))))))))))))))))))))))))))))))⟩

set_option maxHeartbeats 0 in
theorem n8d_ok_c1_b53 : chk (cfN8 brs_c1_b53) brs_c1_b53.sh table 0 1 = true := by decide +kernel

def brs_c1_b54 : Br :=
  ⟨false, false, true, [q 6639078357891625 8796093022208, q 0 1, q 6813733580940587 8796093022208, q 3314819972339077 8796093022208, q 0 1, q 1000 1, q 0 1], q 3958149491310269 4503599627370496, q 6305039478318695 18014398509481984, q 3 8,
   (.s (.s (.s (.s (.s (.s (.s (.s (.s (.s .t .t) .t) .t) .t) .t) .t) .t) .t) (.s .t .t)) (.s (.s (.s .t (.s .t .t)) (.s (.s (.s .t .t) (.s (.s .t (.s .t .t)) (.s (.s (.s .t .t) (.s .t .t)) (.s (.s .t .t) .t)))) (.s (.s (.s .t .t) .t) .t))) (.s (.s (.s .t .t) .t) (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t .t))))))))))))))))))))))))⟩

set_option maxHeartbeats 0 in
theorem n8d_ok_c1_b54 : chk (cfN8 brs_c1_b54) brs_c1_b54.sh table 0 1 = true := by decide +kernel

def brs_c1_b55 : Br :=
  ⟨false, false, false, [q 3283045864811819 4398046511104, q 0 1, q 842593369084075 1099511627776, q 6675753723606965 17592186044416, q 0 1, q 1000 1, q 1000 1], q 3958149491310269 4503599627370496, q 6305039478318695 18014398509481984, q 3 8,
   (.s (.s (.s (.s (.s (.s (.s (.s (.s (.s .t .t) .t) .t) .t) .t) .t) .t) .t) (.s (.s .t .t) (.s .t .t))) (.s (.s (.s (.s .t .t) (.s .t (.s .t .t))) (.s (.s (.s .t (.s .t .t)) (.s (.s (.s .t .t) (.s .t (.s .t .t))) (.s (.s (.s (.s .t .t) (.s .t .t)) (.s (.s .t .t) (.s .t .t))) (.s (.s (.s .t .t) .t) (.s .t .t))))) (.s (.s (.s (.s .t .t) .t) (.s .t .t)) (.s .t .t)))) (.s (.s (.s (.s .t .t) .t) (.s .t .t)) (.s (.s .t .t) (.s (.s .t .t) (.s (.s .t .t) (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t .t))))))))))))))))))))))))))))))))))))))⟩

set_option maxHeartbeats 0 in
theorem n8d_ok_c1_b55 : chk (cfN8 brs_c1_b55) brs_c1_b55.sh table 0 1 = true := by decide +kernel

def brs_c1_b56 : Br :=
  ⟨false, true, true, [q 830291424792985 1099511627776, q 0 1, q 3408493310696421 4398046511104, q 6623665218872231 17592186044416, q 0 1, q 1000 1, q 0 1], q 3958149491310269 4503599627370496, q 6305039478318695 18014398509481984, q 3 8,
   (.s (.s (.s (.s (.s (.s (.s (.s (.s (.s .t .t) .t) .t) .t) .t) .t) .t) .t) (.s .t .t)) (.s (.s (.s .t (.s .t .t)) (.s (.s (.s .t .t) (.s (.s .t (.s .t .t)) (.s (.s (.s .t .t) (.s .t .t)) (.s (.s .t .t) .t)))) (.s (.s (.s .t .t) .t) .t))) (.s (.s (.s .t .t) .t) (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t .t))))))))))))))))))))))))⟩

set_option maxHeartbeats 0 in
theorem n8d_ok_c1_b56 : chk (cfN8 brs_c1_b56) brs_c1_b56.sh table 0 1 = true := by decide +kernel

def brs_c1_b57 : Br :=
  ⟨false, true, false, [q 3284672385028153 4398046511104, q 0 1, q 1685999998276317 2199023255552, q 6669778997813695 17592186044416, q 0 1, q 1000 1, q 1000 1], q 3958149491310269 4503599627370496, q 6305039478318695 18014398509481984, q 3 8,
   (.s (.s (.s (.s (.s (.s (.s (.s (.s (.s .t .t) .t) .t) .t) .t) .t) .t) .t) (.s (.s .t .t) (.s .t .t))) (.s (.s (.s (.s .t .t) (.s .t (.s .t .t))) (.s (.s (.s .t (.s .t .t)) (.s (.s (.s .t .t) (.s .t (.s .t .t))) (.s (.s (.s (.s .t .t) (.s .t .t)) (.s (.s .t .t) (.s .t .t))) (.s (.s (.s .t .t) .t) (.s .t .t))))) (.s (.s (.s (.s .t .t) .t) (.s .t .t)) (.s .t .t)))) (.s (.s (.s (.s .t .t) .t) (.s .t .t)) (.s (.s .t .t) (.s (.s .t .t) (.s (.s .t .t) (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t .t))))))))))))))))))))))))))))))))))))))⟩

set_option maxHeartbeats 0 in
theorem n8d_ok_c1_b57 : chk (cfN8 brs_c1_b57) brs_c1_b57.sh table 0 1 = true := by decide +kernel

def brs_c1_b58 : Br :=
  ⟨true, false, true, [q 6131367096507449 8796093022208, q 0 1, q 6306022319556411 8796093022208, q 6971833689306155 17592186044416, q 0 1, q 1000 1, q 0 1], q 3958149491310269 4503599627370496, q 5854679515581645 18014398509481984, q 6305039478318695 18014398509481984,
   (.s (.s (.s (.s (.s (.s (.s (.s (.s (.s .t .t) .t) .t) .t) .t) .t) .t) .t) (.s .t (.s .t .t))) (.s (.s (.s .t (.s .t (.s .t .t))) (.s (.s (.s (.s .t .t) (.s (.s .t .t) (.s (.s .t .t) (.s .t .t)))) (.s (.s (.s (.s .t .t) .t) (.s .t .t)) (.s .t .t))) (.s (.s .t .t) .t))) (.s (.s .t .t) (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t .t))))))))))))))))))))))))⟩

set_option maxHeartbeats 0 in
theorem n8d_ok_c1_b58 : chk (cfN8 brs_c1_b58) brs_c1_b58.sh table 0 1 = true := by decide +kernel

def brs_c1_b59 : Br :=
  ⟨true, false, false, [q 2976810595523057 4398046511104, q 0 1, q 1532069103523769 2199023255552, q 3543977841929615 8796093022208, q 0 1, q 1000 1, q 1000 1], q 3958149491310269 4503599627370496, q 5854679515581645 18014398509481984, q 6305039478318695 18014398509481984,
   (.s (.s (.s (.s (.s (.s (.s (.s (.s (.s .t .t) .t) .t) .t) .t) .t) .t) .t) (.s (.s .t .t) (.s .t .t))) (.s (.s (.s (.s .t .t) (.s (.s .t .t) (.s .t (.s .t .t)))) (.s (.s (.s (.s .t (.s .t .t)) (.s (.s .t (.s .t .t)) (.s (.s .t (.s .t .t)) (.s (.s .t .t) (.s .t .t))))) (.s (.s (.s (.s (.s .t .t) (.s .t .t)) (.s .t .t)) (.s .t .t)) (.s (.s .t .t) .t))) (.s (.s (.s .t .t) .t) (.s .t .t)))) (.s (.s (.s .t .t) (.s .t .t)) (.s (.s .t .t) (.s (.s .t .t) (.s (.s .t .t) (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t .t))))))))))))))))))))))))))))))))))))))⟩

set_option maxHeartbeats 0 in
theorem n8d_ok_c1_b59 : chk (cfN8 brs_c1_b59) brs_c1_b59.sh table 0 1 = true := by decide +kernel

def brs_c1_b60 : Br :=
  ⟨true, true, true, [q 1533787530181159 2199023255552, q 0 1, q 3154902671886799 4398046511104, q 3482752461305667 8796093022208, q 0 1, q 1000 1, q 0 1], q 3958149491310269 4503599627370496, q 5854679515581645 18014398509481984, q 6305039478318695 18014398509481984,
   (.s (.s (.s (.s (.s (.s (.s (.s (.s (.s .t .t) .t) .t) .t) .t) .t) .t) .t) (.s .t (.s .t .t))) (.s (.s (.s .t (.s .t (.s .t .t))) (.s (.s (.s (.s .t .t) (.s (.s .t .t) (.s (.s .t .t) (.s .t .t)))) (.s (.s (.s (.s .t .t) .t) (.s .t .t)) (.s .t .t))) (.s (.s .t .t) .t))) (.s (.s .t .t) (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t .t))))))))))))))))))))))))⟩

set_option maxHeartbeats 0 in
theorem n8d_ok_c1_b60 : chk (cfN8 brs_c1_b60) brs_c1_b60.sh table 0 1 = true := by decide +kernel

def brs_c1_b61 : Br :=
  ⟨true, true, false, [q 5957404215282225 8796093022208, q 0 1, q 6132059438331187 8796093022208, q 7081626917151313 17592186044416, q 0 1, q 1000 1, q 1000 1], q 3958149491310269 4503599627370496, q 5854679515581645 18014398509481984, q 6305039478318695 18014398509481984,
   (.s (.s (.s (.s (.s (.s (.s (.s (.s (.s .t .t) .t) .t) .t) .t) .t) .t) .t) (.s (.s .t .t) (.s .t .t))) (.s (.s (.s (.s .t .t) (.s (.s .t .t) (.s .t (.s .t .t)))) (.s (.s (.s (.s .t (.s .t .t)) (.s (.s .t (.s .t .t)) (.s (.s .t (.s .t .t)) (.s (.s .t .t) (.s .t .t))))) (.s (.s (.s (.s (.s .t .t) (.s .t .t)) (.s .t .t)) (.s .t .t)) (.s (.s .t .t) .t))) (.s (.s (.s .t .t) .t) (.s .t .t)))) (.s (.s (.s .t .t) (.s .t .t)) (.s (.s .t .t) (.s (.s .t .t) (.s (.s .t .t) (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t .t))))))))))))))))))))))))))))))))))))))⟩

set_option maxHeartbeats 0 in
theorem n8d_ok_c1_b61 : chk (cfN8 brs_c1_b61) brs_c1_b61.sh table 0 1 = true := by decide +kernel

def brs_c1_b62 : Br :=
  ⟨false, false, true, [q 3064809570191237 4398046511104, q 0 1, q 1576068590857859 2199023255552, q 6969848399539479 17592186044416, q 0 1, q 1000 1, q 0 1], q 3958149491310269 4503599627370496, q 5854679515581645 18014398509481984, q 6305039478318695 18014398509481984,
   (.s (.s (.s (.s (.s (.s (.s (.s (.s (.s .t .t) .t) .t) .t) .t) .t) .t) .t) (.s .t (.s .t .t))) (.s (.s (.s .t (.s .t (.s .t .t))) (.s (.s (.s (.s .t .t) (.s (.s .t .t) (.s (.s .t .t) (.s .t .t)))) (.s (.s (.s (.s .t .t) .t) (.s .t .t)) (.s .t .t))) (.s (.s .t .t) .t))) (.s (.s .t .t) (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t .t))))))))))))))))))))))))⟩

set_option maxHeartbeats 0 in
theorem n8d_ok_c1_b62 : chk (cfN8 brs_c1_b62) brs_c1_b62.sh table 0 1 = true := by decide +kernel

def brs_c1_b63 : Br :=
  ⟨false, false, false, [q 5951873234940063 8796093022208, q 0 1, q 6126528457989025 8796093022208, q 7085970394079459 17592186044416, q 0 1, q 1000 1, q 1000 1], q 3958149491310269 4503599627370496, q 5854679515581645 18014398509481984, q 6305039478318695 18014398509481984,
   (.s (.s (.s (.s (.s (.s (.s (.s (.s (.s .t .t) .t) .t) .t) .t) .t) .t) .t) (.s (.s .t .t) (.s .t .t))) (.s (.s (.s (.s .t .t) (.s (.s .t .t) (.s .t (.s .t .t)))) (.s (.s (.s (.s .t (.s .t .t)) (.s (.s .t (.s .t .t)) (.s (.s .t (.s .t .t)) (.s (.s .t .t) (.s .t .t))))) (.s (.s (.s (.s (.s .t .t) (.s .t .t)) (.s .t .t)) (.s .t .t)) (.s (.s .t .t) .t))) (.s (.s (.s .t .t) .t) (.s .t .t)))) (.s (.s (.s .t .t) (.s .t .t)) (.s (.s .t .t) (.s (.s .t .t) (.s (.s .t .t) (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t .t))))))))))))))))))))))))))))))))))))))⟩

set_option maxHeartbeats 0 in
theorem n8d_ok_c1_b63 : chk (cfN8 brs_c1_b63) brs_c1_b63.sh table 0 1 = true := by decide +kernel

def brs_c1_b64 : Br :=
  ⟨false, true, true, [q 1533350541149915 2199023255552, q 0 1, q 3154028693824311 4398046511104, q 6963519632844659 17592186044416, q 0 1, q 1000 1, q 0 1], q 3958149491310269 4503599627370496, q 5854679515581645 18014398509481984, q 6305039478318695 18014398509481984,
   (.s (.s (.s (.s (.s (.s (.s (.s (.s (.s .t .t) .t) .t) .t) .t) .t) .t) .t) (.s .t (.s .t .t))) (.s (.s (.s .t (.s .t (.s .t .t))) (.s (.s (.s (.s .t .t) (.s (.s .t .t) (.s (.s .t .t) (.s .t .t)))) (.s (.s (.s (.s .t .t) .t) (.s .t .t)) (.s .t .t))) (.s (.s .t .t) .t))) (.s (.s .t .t) (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t .t))))))))))))))))))))))))⟩

set_option maxHeartbeats 0 in
theorem n8d_ok_c1_b64 : chk (cfN8 brs_c1_b64) brs_c1_b64.sh table 0 1 = true := by decide +kernel

def brs_c1_b65 : Br :=
  ⟨false, true, false, [q 23264282262333 34359738368, q 0 1, q 3065155741103105 4398046511104, q 7079641627384639 17592186044416, q 0 1, q 1000 1, q 1000 1], q 3958149491310269 4503599627370496, q 5854679515581645 18014398509481984, q 6305039478318695 18014398509481984,
   (.s (.s (.s (.s (.s (.s (.s (.s (.s (.s .t .t) .t) .t) .t) .t) .t) .t) .t) (.s (.s .t .t) (.s .t .t))) (.s (.s (.s (.s .t .t) (.s (.s .t .t) (.s .t (.s .t .t)))) (.s (.s (.s (.s .t (.s .t .t)) (.s (.s .t (.s .t .t)) (.s (.s .t (.s .t .t)) (.s (.s .t .t) (.s .t .t))))) (.s (.s (.s (.s (.s .t .t) (.s .t .t)) (.s .t .t)) (.s .t .t)) (.s (.s .t .t) .t))) (.s (.s (.s .t .t) .t) (.s .t .t)))) (.s (.s (.s .t .t) (.s .t .t)) (.s (.s .t .t) (.s (.s .t .t) (.s (.s .t .t) (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t .t))))))))))))))))))))))))))))))))))))))⟩

set_option maxHeartbeats 0 in
theorem n8d_ok_c1_b65 : chk (cfN8 brs_c1_b65) brs_c1_b65.sh table 0 1 = true := by decide +kernel

def brs_c1_b66 : Br :=
  ⟨true, false, true, [q 5606689833999143 8796093022208, q 0 1, q 5781345057048105 8796093022208, q 918529285410443 2199023255552, q 0 1, q 1000 1, q 0 1], q 3958149491310269 4503599627370496, q 1351079888211149 4503599627370496, q 5854679515581645 18014398509481984,
   (.s (.s (.s (.s (.s (.s (.s (.s (.s (.s .t .t) .t) .t) .t) .t) .t) .t) .t) (.s .t (.s .t .t))) (.s (.s (.s (.s .t .t) (.s (.s .t .t) (.s .t (.s .t (.s .t .t))))) (.s (.s (.s (.s (.s (.s .t .t) (.s .t .t)) (.s (.s .t .t) .t)) (.s .t .t)) (.s .t .t)) (.s .t .t))) (.s (.s .t .t) (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t .t))))))))))))))))))))))))⟩

set_option maxHeartbeats 0 in
theorem n8d_ok_c1_b66 : chk (cfN8 brs_c1_b66) brs_c1_b66.sh table 0 1 = true := by decide +kernel

def brs_c1_b67 : Br :=
  ⟨true, false, false, [q 166561467580143 274877906944, q 0 1, q 2752311092806769 4398046511104, q 7535392421760317 17592186044416, q 0 1, q 1000 1, q 1000 1], q 3958149491310269 4503599627370496, q 1351079888211149 4503599627370496, q 5854679515581645 18014398509481984,
   (.s (.s (.s (.s (.s (.s (.s (.s (.s (.s .t .t) .t) .t) .t) .t) .t) .t) (.s .t .t)) (.s (.s .t .t) (.s .t (.s .t .t)))) (.s (.s (.s (.s .t (.s .t .t)) (.s (.s .t .t) (.s (.s .t .t) (.s (.s .t .t) (.s .t (.s .t .t)))))) (.s (.s (.s (.s (.s (.s (.s .t .t) (.s .t .t)) (.s (.s .t .t) (.s .t .t))) (.s (.s (.s .t .t) .t) (.s .t .t))) (.s (.s .t .t) .t)) (.s (.s .t .t) .t)) (.s (.s .t .t) .t))) (.s (.s (.s .t .t) (.s .t .t)) (.s (.s .t .t) (.s (.s .t .t) (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t .t))))))))))))))))))))))))))))))))))))))⟩

set_option maxHeartbeats 0 in
theorem n8d_ok_c1_b67 : chk (cfN8 brs_c1_b67) brs_c1_b67.sh table 0 1 = true := by decide +kernel

def brs_c1_b68 : Br :=
  ⟨true, true, true, [q 2805468282971595 4398046511104, q 0 1, q 723198973624019 1099511627776, q 57356038250157 137438953472, q 0 1, q 1000 1, q 0 1], q 3958149491310269 4503599627370496, q 1351079888211149 4503599627370496, q 5854679515581645 18014398509481984,
   (.s (.s (.s (.s (.s (.s (.s (.s (.s (.s .t .t) .t) .t) .t) .t) .t) .t) .t) (.s .t (.s .t .t))) (.s (.s (.s (.s .t .t) (.s (.s .t .t) (.s .t (.s .t (.s .t .t))))) (.s (.s (.s (.s (.s (.s .t .t) (.s .t .t)) (.s (.s .t .t) .t)) (.s .t .t)) (.s .t .t)) (.s .t .t))) (.s (.s .t .t) (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t .t))))))))))))))))))))))))⟩

set_option maxHeartbeats 0 in
theorem n8d_ok_c1_b68 : chk (cfN8 brs_c1_b68) brs_c1_b68.sh table 0 1 = true := by decide +kernel

def brs_c1_b69 : Br :=
  ⟨true, true, false, [q 5334213694526819 8796093022208, q 0 1, q 5508868917575781 8796093022208, q 1882182758620827 4398046511104, q 0 1, q 1000 1, q 1000 1], q 3958149491310269 4503599627370496, q 1351079888211149 4503599627370496, q 5854679515581645 18014398509481984,
   (.s (.s (.s (.s (.s (.s (.s (.s (.s (.s .t .t) .t) .t) .t) .t) .t) .t) (.s .t .t)) (.s (.s .t .t) (.s .t (.s .t .t)))) (.s (.s (.s (.s .t (.s .t .t)) (.s (.s .t .t) (.s (.s .t .t) (.s (.s .t .t) (.s .t (.s .t .t)))))) (.s (.s (.s (.s (.s (.s (.s .t .t) (.s .t .t)) (.s (.s .t .t) (.s .t .t))) (.s (.s (.s .t .t) .t) (.s .t .t))) (.s (.s .t .t) .t)) (.s (.s .t .t) .t)) (.s (.s .t .t) .t))) (.s (.s (.s .t .t) (.s .t .t)) (.s (.s .t .t) (.s (.s .t .t) (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t .t))))))))))))))))))))))))))))))))))))))⟩

set_option maxHeartbeats 0 in
theorem n8d_ok_c1_b69 : chk (cfN8 brs_c1_b69) brs_c1_b69.sh table 0 1 = true := by decide +kernel

def brs_c1_b70 : Br :=
  ⟨false, false, true, [q 5605091235380467 8796093022208, q 0 1, q 5779746458429429 8796093022208, q 1836535433362613 4398046511104, q 0 1, q 1000 1, q 0 1], q 3958149491310269 4503599627370496, q 1351079888211149 4503599627370496, q 5854679515581645 18014398509481984,
   (.s (.s (.s (.s (.s (.s (.s (.s (.s (.s .t .t) .t) .t) .t) .t) .t) .t) .t) (.s .t (.s .t .t))) (.s (.s (.s (.s .t .t) (.s (.s .t .t) (.s .t (.s .t (.s .t .t))))) (.s (.s (.s (.s (.s (.s .t .t) (.s .t .t)) (.s (.s .t .t) .t)) (.s .t .t)) (.s .t .t)) (.s .t .t))) (.s (.s .t .t) (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t .t))))))))))))))))))))))))⟩

set_option maxHeartbeats 0 in
theorem n8d_ok_c1_b70 : chk (cfN8 brs_c1_b70) brs_c1_b70.sh table 0 1 = true := by decide +kernel

def brs_c1_b71 : Br :=
  ⟨false, false, false, [q 5328368363945901 8796093022208, q 0 1, q 5503023586994863 8796093022208, q 7533299871927225 17592186044416, q 0 1, q 1000 1, q 1000 1], q 3958149491310269 4503599627370496, q 1351079888211149 4503599627370496, q 5854679515581645 18014398509481984,
   (.s (.s (.s (.s (.s (.s (.s (.s (.s (.s .t .t) .t) .t) .t) .t) .t) .t) (.s .t .t)) (.s (.s .t .t) (.s .t (.s .t .t)))) (.s (.s (.s (.s .t (.s .t .t)) (.s (.s .t .t) (.s (.s .t .t) (.s (.s .t .t) (.s .t (.s .t .t)))))) (.s (.s (.s (.s (.s (.s (.s .t .t) (.s .t .t)) (.s (.s .t .t) (.s .t .t))) (.s (.s (.s .t .t) .t) (.s .t .t))) (.s (.s .t .t) .t)) (.s (.s .t .t) .t)) (.s (.s .t .t) .t))) (.s (.s (.s .t .t) (.s .t .t)) (.s (.s .t .t) (.s (.s .t .t) (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t .t))))))))))))))))))))))))))))))))))))))⟩

set_option maxHeartbeats 0 in
theorem n8d_ok_c1_b71 : chk (cfN8 brs_c1_b71) brs_c1_b71.sh table 0 1 = true := by decide +kernel

def brs_c1_b72 : Br :=
  ⟨false, true, true, [q 350583622956645 549755813888, q 0 1, q 2891996595177641 4398046511104, q 7339480346200565 17592186044416, q 0 1, q 1000 1, q 0 1], q 3958149491310269 4503599627370496, q 1351079888211149 4503599627370496, q 5854679515581645 18014398509481984,
   (.s (.s (.s (.s (.s (.s (.s (.s (.s (.s .t .t) .t) .t) .t) .t) .t) .t) .t) (.s .t (.s .t .t))) (.s (.s (.s (.s .t .t) (.s (.s .t .t) (.s .t (.s .t (.s .t .t))))) (.s (.s (.s (.s (.s (.s .t .t) (.s .t .t)) (.s (.s .t .t) .t)) (.s .t .t)) (.s .t .t)) (.s .t .t))) (.s (.s .t .t) (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t .t))))))))))))))))))))))))⟩

set_option maxHeartbeats 0 in
theorem n8d_ok_c1_b72 : chk (cfN8 brs_c1_b72) brs_c1_b72.sh table 0 1 = true := by decide +kernel

def brs_c1_b73 : Br :=
  ⟨false, true, false, [q 1333153773972487 2199023255552, q 0 1, q 2753635159469455 4398046511104, q 1881659621165945 4398046511104, q 0 1, q 1000 1, q 1000 1], q 3958149491310269 4503599627370496, q 1351079888211149 4503599627370496, q 5854679515581645 18014398509481984,
   (.s (.s (.s (.s (.s (.s (.s (.s (.s (.s .t .t) .t) .t) .t) .t) .t) .t) (.s .t .t)) (.s (.s .t .t) (.s .t (.s .t .t)))) (.s (.s (.s (.s .t (.s .t .t)) (.s (.s .t .t) (.s (.s .t .t) (.s (.s .t .t) (.s .t (.s .t .t)))))) (.s (.s (.s (.s (.s (.s (.s .t .t) (.s .t .t)) (.s (.s .t .t) (.s .t .t))) (.s (.s (.s .t .t) .t) (.s .t .t))) (.s (.s .t .t) .t)) (.s (.s .t .t) .t)) (.s (.s .t .t) .t))) (.s (.s (.s .t .t) (.s .t .t)) (.s (.s .t .t) (.s (.s .t .t) (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t .t))))))))))))))))))))))))))))))))))))))⟩

set_option maxHeartbeats 0 in
theorem n8d_ok_c1_b73 : chk (cfN8 brs_c1_b73) brs_c1_b73.sh table 0 1 = true := by decide +kernel

def brs_c1_b74 : Br :=
  ⟨true, false, true, [q 5071017122612895 8796093022208, q 0 1, q 5245672345661857 8796093022208, q 7763348113271273 17592186044416, q 0 1, q 1000 1, q 0 1], q 3958149491310269 4503599627370496, q 2476979795053773 9007199254740992, q 1351079888211149 4503599627370496,
   (.s (.s (.s (.s (.s (.s (.s (.s (.s (.s .t .t) .t) .t) .t) .t) .t) .t) .t) (.s .t (.s .t .t))) (.s (.s (.s (.s .t (.s .t .t)) (.s (.s .t (.s .t (.s .t .t))) (.s (.s (.s .t (.s .t .t)) (.s (.s .t .t) (.s .t .t))) (.s (.s .t .t) .t)))) (.s (.s (.s .t .t) .t) (.s .t .t))) (.s (.s .t .t) (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t (.s .t .t))))))))))))))))))))))))⟩

set_option maxHeartbeats 0 in
theorem n8d_ok_c1_b74 : chk (cfN8 brs_c1_b74) brs_c1_b74.sh table 0 1 = true := by decide +kernel

end UCBoxe369
#print axioms UCBoxe369.n8d_ok_c1_b50
#print axioms UCBoxe369.n8d_ok_c1_b51
#print axioms UCBoxe369.n8d_ok_c1_b52
#print axioms UCBoxe369.n8d_ok_c1_b53
#print axioms UCBoxe369.n8d_ok_c1_b54
#print axioms UCBoxe369.n8d_ok_c1_b55
#print axioms UCBoxe369.n8d_ok_c1_b56
#print axioms UCBoxe369.n8d_ok_c1_b57
#print axioms UCBoxe369.n8d_ok_c1_b58
#print axioms UCBoxe369.n8d_ok_c1_b59
#print axioms UCBoxe369.n8d_ok_c1_b60
#print axioms UCBoxe369.n8d_ok_c1_b61
#print axioms UCBoxe369.n8d_ok_c1_b62
#print axioms UCBoxe369.n8d_ok_c1_b63
#print axioms UCBoxe369.n8d_ok_c1_b64
#print axioms UCBoxe369.n8d_ok_c1_b65
#print axioms UCBoxe369.n8d_ok_c1_b66
#print axioms UCBoxe369.n8d_ok_c1_b67
#print axioms UCBoxe369.n8d_ok_c1_b68
#print axioms UCBoxe369.n8d_ok_c1_b69
#print axioms UCBoxe369.n8d_ok_c1_b70
#print axioms UCBoxe369.n8d_ok_c1_b71
#print axioms UCBoxe369.n8d_ok_c1_b72
#print axioms UCBoxe369.n8d_ok_c1_b73
#print axioms UCBoxe369.n8d_ok_c1_b74
