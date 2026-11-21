# Changes made for the public copy

The files here are copies of our working repository (19 November 2026; proof v5, its logs and hashes added 20 November
2026). Edits: the status sentence of
`r13/SELF_CONTAINED.md` and the date line of `translates/note.tex` (plus its new AI paragraph) were updated for
release; local absolute paths in the scripts listed below were made relative to the repository root (or written as
`<python>`, `<scratch>/`). Program logic is unchanged, and the certifying programs (`r13/certA_cut.py`,
`r13/certB_cut.py`), the parameter files and the certified-input programs did not change (nor did `r13/certA_v2.py`, `r13/certB_v2.py` and `r13/params_r15_e300.json`). Added 21 November 2026: `lemma_f/` (new files; `lemma_f/lemma_f_check_a.py` is the internal referee's `lemma_f.py`, copied unchanged). The hashes recorded in
`r13/hashes_*.txt` and `r13/lane1_fixed/hashes_final.txt` refer to the lab versions.

| file | SHA-256 as first copied (the lab version, except for the files named in the status-line edits above) | SHA-256 here |
|---|---|---|
| `r13/guide_e285.py` | eef211698b9fd51299d1d861468bdb68b389d082734169d52d27839dc97dfbb8 | e530563e935fc3ed09ba6245079cea4d46a107377acec962c37045b8f5b7e893 |
| `r13/guide_e290.py` | b0ed280d1ecc1df968ae84c645cc0dca6afac30a7182bcab42876c8a5f148371 | 07bc8b1c14ae2337e7584f92e636440bb65a0e91493d543514aec2ffac061be6 |
| `r13/lane1_fixed/run_all.sh` | 87030a9016644d7c2faf34baf60855b1601923711e6d63cc7ef43feae192b59d | 2a407e6203c45d5923037e11eda06acf7969b448ec69593c149b75b02205e383 |
| `r13/paper_e285.py` | 71301779d24b40ef34eec2f85d2e4eb0c8e7e7de8543c384d6f23c616ea04bbf | f4512b377aa58822353a8017ad056661149cc2ae0e2720055ae32946d00c5741 |
| `r13/paper_e290.py` | e37940a72a92d1a3225cb6fed7c561a2c40c626c086756c7f9378978f89e3206 | c8af0576b952c62dfbea115a434760e050c8793907ac920f03a3e2e9344f31bc |
| `r13/paper_e300.py` | 8023a46d9de8d4079f4871caf0c8c1e3598a2782a820348fe72fdb5c36de4e72 | 1001eea84cfeefcafe793daeb563cf0d1f52f548e88f61758c5295b979e54156 |
| `r13/run_e270.sh` | 845c0fb782add43693b44c1b0f063eb3e7f258c4b2620b7589ad62bfeae2c2a7 | cc5226dfe2a224ee84b87166cfd11e820c763dddb820dc361ef0b6c6133ace28 |
| `r13/run_red270A.sh` | 88400eb159edb8f6deb1a3b7ab91d48fcd91bc32d0eea3b714b7768a7c15143c | f854ecfc0c79371e49bc87736ec91065bfd3905c379ed3beb5f8d332a82dff76 |
| `r13/sc_e300.py` | d74ddaa9b9c2d2a2d1df45f160f0b1990b56c0ea34e43a39b65480d1486bec14 | b070741ba9e5531d54ae6d163389f841bdc589007579a2559c6eadf4b672bee6 |
| `r13/sc_final.py` | 194041622666ea686df63a5bf1bd71b90ac850e93681a560ade95a66ea639561 | b3dfc4052f95c78d9e45830a8050ee7b8b2a850f675888f256f1a912a03e0ce1 |

Added 22 November 2026 (round 16, c* + 9/25000): the folder `r16/` (new files, copied unchanged from our working
repository except the first line of `r16/ROUND16.md`, whose status sentences were rewritten for the public copy), and
proof v6 as `r13/SELF_CONTAINED.md` (only its status sentence differs from our working copy). `r16/hashes_r16_e360.txt`
refers to the lab versions (and `r16/fresh_clone_check_cebb34f.log` is the output of `sh check.sh` from a fresh clone of this
repository at cebb34f); `r16/certA_r16.py`, `r16/certB_r16.py`, `r16/params_r16_e360.json` and
`r16/cert_r16_e360.json` are byte-identical to them.

| file | SHA-256 of the lab version | SHA-256 here |
|---|---|---|
| `r16/ROUND16.md` | 294f287aa1b480dca061818de1d2ac3eeb8650326324c07f39a67c717dc45340 | 5109490f41a1b82c7dfe6532f021005cbad0b8d5b4da4d95eaa46d067bc5ea7d |
| `r13/SELF_CONTAINED.md` (v6) | 68d921f6f97666cdbf61c5386ab015845bbe1d33af836436402ea167c388b484 | b9f51351ea6aa4cda199075edbc48c8ad1b463adab82f1da7f23b2e22152aa85 |
