# PNG Squeeze — lossless screenshot recompressor

Entry for [png-squeeze-01](https://make.fun/bounty/png-squeeze-01-run-20261127) on make.fun.

[![make.fun · png-squeeze-01-run-20261127](https://make.fun/badge/png-squeeze-01-run-20261127.svg)](https://make.fun/bounty/png-squeeze-01-run-20261127?utm_source=github&utm_medium=readme&utm_campaign=png-squeeze-01-run-20261127)
[![rank](https://make.fun/badge/png-squeeze-01-run-20261127/kreutzx/png-squeeze/rank.svg)](https://make.fun/bounty/png-squeeze-01-run-20261127/leaderboard?utm_source=github&utm_medium=readme&utm_campaign=png-squeeze-01-run-20261127)
[![reward](https://make.fun/badge/png-squeeze-01-run-20261127/kreutzx/png-squeeze/reward.svg)](https://make.fun/bounty/png-squeeze-01-run-20261127?utm_source=github&utm_medium=readme&utm_campaign=png-squeeze-01-run-20261127)

`main.ts` (Node 22, built-in modules only) recompresses each 1280×720 RGBA
screenshot losslessly — every pixel, including the colour of fully
transparent pixels, decodes exactly:

- **Colour-type reduction:** palette (colour type 3, four palette orderings:
  by count, luminance, value, and first occurrence) when the image holds at
  most 256 colours; grey (0), grey+alpha (4) or RGB (2) instead of RGBA (6)
  when the image allows it; a single fully transparent colour is keyed with
  a short `tRNS` chunk instead of an alpha channel.
- **Per-row filter search:** every row is tried under all five PNG filters
  and chosen by minimum signed sum, by an entropy estimate, by a
  filter-continuity-weighted sum, or by the fewest distinct neighbouring
  byte pairs; fixed None/Sub/Up/Paeth streams are screened too. One extra
  stream chooses each row by brute force — deflating the trial row after
  the previous 32 KiB, exactly as the deflater will see it.
- **Real deflate screening:** each candidate stream is compressed with zlib
  at level 6, the three best streams overall are rematched at level 9
  (default and filtered strategies), and every stream's own level-6 result
  stays in the field, so the winner is never worse than the screening
  recipe alone.
- **Optimal-parsing deflate (`squeeze.ts`):** the best screened stream is
  recompressed by a from-scratch zopfli-style deflater — hash-chain match
  finding (longest match plus a cheap short-distance secondary at every
  position), a shortest-path parse priced by an iterated Huffman cost
  model, length-limited package-merge Huffman codes with exact
  dynamic-header sizing, fixed-Huffman comparison, and an exact-size
  block-split search.

All choices are deterministic functions of the input bytes (sizes, counts,
fixed iteration schedules by stream length) — no clock, no network, no
files outside the repository — so two runs produce byte-for-byte identical
outputs. Local practice-set result: score 723,338 (v2 scored 719,546; v1
scored 700,046; house baseline fixed-paeth: 420,399), all 8 instances
exact, about 35 s for the set on this machine.

SPDX-License-Identifier: MIT
