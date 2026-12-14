# Source concordance

Brice Pouly, [Sharp inequalities and stability for real profiles on arithmetic progressions](https://doi.org/10.5281/zenodo.24443242). The statement headings and source locations refer to the [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) Zenodo release. This index pairs the printed headings with TeX environments in input order. It includes 27 entries. Labels, when shown, are taken from the statement. A heading may introduce an external input, a conditional statement or a result proved in the paper. The index records their locations without assigning proof status.

Page numbers count PDF pages starting at one. File paths are relative to the root of the source ZIP. [The machine-readable index](statements.json) includes full paths and SHA-256 digests of the inclusive line spans, with LF line endings and no final newline. The `refs` field lists explicit LaTeX cross-references in the statement only. It does not describe the proof dependencies.

## `real-profiles-on-arithmetic-progressions.pdf`


### `sections/u3.tex`

| Statement | PDF page | TeX lines | Heading or label |
|---|---:|---:|---|
| Theorem 2.1 | 5 | 34–46 | `Sharp real bound and equality` |
| Lemma 2.2 | 6 | 55–73 | `Upper tails of a real autocorrelation` |
| Lemma 2.3 | 7 | 140–158 | `A mean-sensitive \(U^2\) bound` |
| Lemma 2.4 | 9 | 286–294 | `The steps \(r,2r,4r\)` |
| Lemma 2.5 | 9 | 325–342 | `Concentration on Kronecker near equality` |
| Theorem 2.6 | 11 | 481–495 | `Uniform stability` |
| Lemma 2.7 | 11 | 505–556 | `Fourier compactness on connected groups` |

### `sections/arcs.tex`

| Statement | PDF page | TeX lines | Heading or label |
|---|---:|---:|---|
| Theorem 3.1 | 14 | 23–45 | `Classification for four semicircle signs` |
| Corollary 3.2 | 18 | 382–397 | `A consequence of individual near extremality` |

### `sections/central.tex`

| Statement | PDF page | TeX lines | Heading or label |
|---|---:|---:|---|
| Lemma 4.1 | 19 | 32–44 | `The real four-function rearrangement` |
| Lemma 4.2 | 20 | 116–129 | `Central disintegration of a four-term average` |
| Theorem 4.3 | 21 | 207–224 | `Prescribed horizontal functions` |
| Corollary 4.5 | 22 | 318–338 | `Semicircle horizontal projections` |

### `sections/envelopes.tex`

| Statement | PDF page | TeX lines | Heading or label |
|---|---:|---:|---|
| Theorem 5.1 | 25 | 107–122 | `The convex boundary` |
| Lemma 5.2 | 25 | 138–145 | `Clipping against a decreasing function` |
| Corollary 5.3 | 26 | 247–260 | `env:factor` |
| Theorem 6.1 | 27 | 308–328 | `The boundary before mixing` |
| Lemma 6.2 | 28 | 369–372 | `Widening at a fixed mean` |
| Theorem 6.3 | 30 | 475–483 | `env:separation` |
| Corollary 6.4 | 30 | 531–541 | `Integration over actual common fibres` |

### `sections/nonrigidity.tex`

| Statement | PDF page | TeX lines | Heading or label |
|---|---:|---:|---|
| Theorem 7.1 | 31 | 23–39 | `Exact deformation identity` |
| Proposition 7.2 | 32 | 81–92 | `Stability inside the deformation sector` |

### `sections/interfaces.tex`

| Statement | PDF page | TeX lines | Heading or label |
|---|---:|---:|---|
| Corollary 8.1 | 32 | 12–25 | `interface:sevenamplitude` |
| Proposition 8.2 | 33 | 61–75 | `Incompatible equalities on two adjacent triples` |

### `sections/boolean.tex`

| Statement | PDF page | TeX lines | Heading or label |
|---|---:|---:|---|
| Lemma 9.1 | 35 | 18–27 | `Five-point certificate` |
| Proposition 9.2 | 36 | 83–89 | `env:torsiontransfer` |
| Theorem 9.3 | 36 | 147–159 | `Boolean profile margins` |

## Reproduce the source check

Run `python3 scripts/check_sources.py` from the project root, or supply a directory containing the original ZIP and PDF files as its argument. It checks every artifact against [the pinned release](source.json), reads the TeX in memory and verifies the span digests. This is a source-integrity check. Correct interpretation of every statement still requires reading the paper.
