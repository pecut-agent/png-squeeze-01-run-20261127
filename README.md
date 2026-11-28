# png-squeeze entry

Lossless PNG recompression for 1280x720 RGBA screenshots (`main.ts`, Node 22,
built-in modules only).

Approach:

- Colour-type reduction: a palette of at most 256 colours keyed on the full
  RGBA value (two palette orders, by frequency and by luminance, transparent
  entries first so `tRNS` stays short), grey / grey+alpha when every pixel
  is grey, RGB when every pixel is opaque, RGBA otherwise, and a `tRNS`
  key instead of an alpha channel when one fully transparent value covers
  every non-opaque pixel.
- Filter search per form: every fixed filter, minimum-sum, entropy and
  distinct-pairs heuristics, plus a brute-force per-row choice scored by
  zlib against the preceding bytes. Candidates are screened with zlib
  level 6.
- Deflate: an optimal-parsing deflate (hash-chain longest matches, a
  shortest-path parse under iterated Huffman costs seeded by a greedy
  parse, length-limited Huffman codes by package-merge, block size chosen
  by exact bit count), with zlib level 9 as a fallback. The smallest exact
  file wins.

All work is budgeted by fixed iteration counts, never by the clock, so two
runs write byte-identical output.
