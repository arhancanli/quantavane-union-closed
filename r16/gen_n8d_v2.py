# D2 step 28 (12 Dec 2026): N8 (d) v2, union-closed e369. Reads the frozen chunk files lean/box/UCBoxN8d_e369_cK.lean (never
# written) and emits into lean/enc/n8d_v2/ (new folder, nothing overwritten):
#   UCN8dv2_cK_pJ.lean : 25 branches (global indices 25J..25J+24 of chunk K), one def + one `decide +kernel` theorem per branch
#                        (own kernel caches per declaration; step-20 measurement 11 s / branch, 0.80 GB peak for 10 branches)
#   UCBoxN8d_e369_cK.lean : combiner with the SAME final names brs_cK : List Br and n8d_ok_cK (same statement as the old chunk),
#                        so lean/box/UCBox_e369.lean is unchanged when n8d_v2 comes first on LEAN_PATH.
#   UCN8dv2_c0_red.lean : red control, branch 3 of chunk 0 with y0 planted as 1000 - 10^6 (as box/UCBoxN8d_e369_c0_red); must FAIL.
# Usage: python3 -I gen_n8d_v2.py [PART_SIZE]
import sys, re, os, hashlib
R = os.path.dirname(os.path.abspath(__file__)); BOX = f"{R}/lean/box"; OUT = f"{R}/lean/enc/n8d_v2"
P = int(sys.argv[1]) if len(sys.argv) > 1 else 25
def ents_of(k):
    s = open(f"{BOX}/UCBoxN8d_e369_c{k}.lean").read()
    m = re.search(r'def (brs_c\d+) : List Br := \[\n(.*?)\]\nset_option maxHeartbeats 0 in\ntheorem (n8d_ok_c\d+) :', s, re.S)
    assert m and m.group(1) == f"brs_c{k}" and m.group(3) == f"n8d_ok_c{k}"
    ents, cur = [], None
    for ln in m.group(2).split('\n'):
        if ln.startswith('  ⟨'):
            if cur is not None: ents.append(cur)
            cur = ln
        elif ln.strip(): cur += '\n' + ln
    ents.append(cur)
    ents = [e.rstrip().rstrip(',') for e in ents]
    for e in ents: assert e.endswith('⟩'), e[-40:]
    # re-join check: the v2 entries, joined as in the old file, reproduce the old list body exactly
    assert ",\n".join(ents) == m.group(2).rstrip('\n').rstrip(), f"rejoin mismatch c{k}"
    return ents
HDR = "import UCBoxTable_e369\n"
def write(path, txt):
    assert not os.path.exists(path) or open(path).read() == txt, f"refuse to overwrite different {path}"
    open(path, 'w').write(txt)
def part(k, j, es, i0, red=False):
    o = [HDR, f"/-! N8 (d) v2, e369, chunk {k} part {j}: branches {i0}..{i0+len(es)-1} of chunk {k} (one declaration per branch)."
         + (" RED CONTROL: planted y0 - 10^6 in branch 3; must FAIL." if red else "") + " -/",
         "set_option maxRecDepth 200000", "namespace UCBoxe369", ""]
    for t, e in enumerate(es):
        i = i0 + t
        o += [f"def brs_c{k}_b{i} : Br :=\n{e}\n",
              f"set_option maxHeartbeats 0 in\ntheorem n8d_ok_c{k}_b{i} : chk (cfN8 brs_c{k}_b{i}) brs_c{k}_b{i}.sh table 0 1 = true := by decide +kernel\n"]
    o += ["end UCBoxe369"] + [f"#print axioms UCBoxe369.n8d_ok_c{k}_b{i0+t}" for t in range(len(es))]
    return "\n".join(o) + "\n"
tot_parts = 0; man = []
for k in range(37):
    es = ents_of(k); n = len(es); parts = [(j, es[j*P:(j+1)*P]) for j in range((n + P - 1)//P)]
    for j, pe in parts:
        write(f"{OUT}/UCN8dv2_c{k}_p{j}.lean", part(k, j, pe, j*P)); tot_parts += 1
    c = ([f"import UCN8dv2_c{k}_p{j}" for j, _ in parts] +
         [f"/-! N8 (d) v2, e369, chunk {k} combiner: brs_c{k} ({n} branches, same order as box/UCBoxN8d_e369_c{k}.lean) and",
          f"    n8d_ok_c{k} with the SAME statement as the old chunk file, from the per-branch theorems of the {len(parts)} parts. -/",
          "set_option maxRecDepth 200000", "namespace UCBoxe369",
          f"def brs_c{k} : List Br := [" + ", ".join(f"brs_c{k}_b{i}" for i in range(n)) + "]",
          f"set_option maxRecDepth 200000 in\ntheorem n8d_ok_c{k} : (brs_c{k}.all fun b => chk (cfN8 b) b.sh table 0 1) = true := by",
          f"  simp only [brs_c{k}, List.all_cons, List.all_nil, " + ", ".join(f"n8d_ok_c{k}_b{i}" for i in range(n)) + ", Bool.and_true]",
          "end UCBoxe369", f"#print axioms UCBoxe369.n8d_ok_c{k}"])
    write(f"{OUT}/UCBoxN8d_e369_c{k}.lean", "\n".join(c) + "\n")
    man.append((k, n, len(parts), hashlib.sha256(",\n".join(es).encode()).hexdigest()[:16]))
    if k == 0:
        b3 = es[3]; assert b3.startswith("  ⟨true, true, false, [q 1000 1,")
        write(f"{OUT}/UCN8dv2_c0_red.lean", part(0, 'red', [b3.replace("[q 1000 1,", "[q (-999000) 1,", 1)], 3, red=True))
write(f"{OUT}/MANIFEST.txt", "chunk branches parts sha256_16(branch list text)\n" + "\n".join(f"c{k} {n} {p} {h}" for k, n, p, h in man) + "\n")
print("RESULT gen_n8d_v2 chunks", len(man), "branches", sum(x[1] for x in man), "parts", tot_parts, "part_size", P)
