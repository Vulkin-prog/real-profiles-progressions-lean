# Sharp inequalities and stability for real profiles on arithmetic progressions

A Lean 4 project for Brice Pouly's [paper](https://doi.org/10.5281/zenodo.24443242), with a single [Palomar manifest](formalization.yaml) in preparation. **Partial formalization.** No submission or registry decision has been made.

## Main results

- [The compact bound](RealProfiles/Main.lean) proves the sharp numerical eighth-power estimate with two extra energy terms. [The second estimate](RealProfiles/SharpSquare.lean) uses a directly proved connected sumset inequality.
- [The dynamical result](RealProfiles/Consequences.lean) is conditional on the stated rotation, projections, spectral representations and existence of the cubic limit. It gives quantitative concentration, with an error for the full family of interior tails.
- [The four-step estimate](RealProfiles/FourTimes.lean) improves the constants 19 and 12 to **8** for every real profile. [A forty-sector example](RealProfiles/Equality.lean) gives exact equality.
- [Optimal averaging of fifth-torsion shifts](RealProfiles/Design.lean) gives an improved [Walsh margin](RealProfiles/Margin.lean) conditional on the finite tests. The centred guarantee increases from 9/500 to at least 7/300 in every dimension.

Two research notes give the arguments and identify the Lean modules at [the verified proof revision](https://github.com/Vulkin-prog/real-profiles-progressions-lean/tree/8062d7175337e28f584f46882ccc093320eb0d9c).

| Note | Files |
|---|---|
| Real correlations near the cubic bound | [PDF](docs/correlations.pdf) · [TeX](docs/correlations.tex) |
| Which fifth-torsion shifts give the best bound? | [PDF](docs/torsion.pdf) · [TeX](docs/torsion.tex) |

The [research log](docs/findings.md) separates Lean results from the written arguments, external computations and pending parts. See the [27 source statements](docs/concordance.md) and [release digests](docs/source.json).

## Reproducibility

Use [Lean v4.37.0-rc2](lean-toolchain) and the locked [manifest](lake-manifest.json). Run the commands from the repository root.

```sh
lake exe cache get
lake build
python3 scripts/axioms.py
lake comparator --paranoid --json
python3 scripts/check_sources.py
```

The comparator requires the supported Linux sandbox and its verifier dependencies. The [independent statements](Challenge.lean) deliberately use the Palomar placeholder convention. The [proof entry point](Solution.lean) imports the mathematical library without those placeholders. All 62 selected statements passed the [local comparison](docs/comparator-report.json) and [Verso rendering check](docs/rendering.json). [Validation](docs/validation.json) records the SHA-256 digests and [axioms](docs/axioms.json) lists dependencies.

For the separate CPU calculations, supply the exact Zenodo ZIP to `python3 -I scripts/diagnostics.py path/to/archive.zip`. This verifies its digest before running its Python verifiers and compiling the two C++ programs. Use Python 3.11 or newer and g++ with x86-64 POPCNT support. The [report](docs/diagnostics.json) includes exact checks of the new examples.

Software is licensed under [Apache-2.0](LICENSE). The mathematical source and accompanying research notes use [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). OpenAI Codex (GPT-6) prepared the formalization, drafts and verification materials at the author's request.
