# Research log

The source is Brice Pouly, [Sharp inequalities and stability for real profiles on arithmetic progressions](https://doi.org/10.5281/zenodo.24443242). The [concordance](concordance.md) indexes all 27 source statements. This log covers a partial formalization. The manuscript has not been revised or submitted.

## Proof coverage and changes

In Lean, `U2` is a fourth power and `U3` an eighth power. The compact profiles are Borel representatives taking values in the closed real unit ball. All group integrations use Haar probability. Conditions on actions and lifted angles may hold almost everywhere.

| Source | Formal result and limit of coverage |
|---|---|
| Theorem 2.1 | `sharp_U3` on compact connected groups. `recursive_bound` and `concentration` on the original space use precisely the data listed below. `extremal` yields a lifted sign with the exact interior autocorrelation law. The final classification by a character and its converse are written arguments. |
| Lemma 2.2 | `upper_tails` for all integer powers at least one, `absolute_moments` and `absolute_third` with an additional defect term. Semicircle attainment is explained separately. |
| Lemma 2.3 | `sharp_U2` gives the full numerical compact estimate with a cubic penalty. `second_recursion` transfers it to the dynamical second limit with spectral data. `second_sign`, `prefix_law` and `exact_law` give necessary equality conditions. The inverse statement about approximate arcs is outstanding. |
| Lemma 2.4 | `eight_bound` proves a stronger inequality for every preserving step with a measurable angular lift. `witness_exact` certifies the sharp cyclic example. |
| Lemma 2.5 | `concentration`, `law_error` and `law_exact` give explicit pointwise estimates before passage to the limit. The deduction of weak convergence is in the accompanying argument. |
| Theorem 2.6 and Lemma 2.7 | Uniform stability towards a character and the corresponding Fourier compactness argument are open in this development. |
| Sections 3 to 8 | The four-sign classification, central disintegration, boundary and nonmixing, deformation and transfer results remain to be proved. No coverage is inferred from using the same progression notation. |
| Lemma 9.1 | Two external exhaustive programs regenerated the six tables. This computation has no kernel certificate yet. |
| Proposition 9.2 | Finite sampling and transfer by Haar averaging are explained in writing. They are the input to the new optimization. |
| Theorem 9.3 | `design` and `design_optimal` establish a sharp universal linear inequality for the normalized shift polynomials. `dual_weights` verifies the required signs in the original level coordinates. `margin` applies the result with explicit test and evaluation hypotheses. The Walsh identification is written. |

## A shorter route to the real bounds

The paper uses an external rearrangement result in the mean-sensitive estimate. The alternative argument proves connected Kneser for a Borel cover of a sumset, then applies it to signed and absolute correlation distances. The moving intersection has exactly the product measure. Truncation gives the penalty (1 − M)³/6 at the fourth power, where M is the mean square of the profile. For compact centred profiles the eighth-power penalty is (1 − M²)³/6 + 2(1 − M)⁴ e, where e is the fourth power.

For general systems the projection is specified by integrals against all bounded factor tests. `hasSpectrum` says that a residual correlation is the Fourier transform of a finite atomless measure. We assume this description for the original observable and its derivatives. The rotation is dense, and multiplication by nonzero integers is surjective. `hasCubicMean` spells out both limits in the real recursion. The project proves the required Wiener estimate, sampling by dense rotations, and stability of the moments along positive strides. Construction of the Kronecker system and the spectral representations from total ergodicity and existence of Host–Kra limits remain external inputs.

Put δ = 1/3 − L for the deficit of the dynamical eighth power, M for the projected energy and e for the projected fourth power. The one-step obstruction yields 3e + δ ≥ 1/25000. It forces (1 − M)⁴ ≤ 62500δ. For 0 < h ≤ min(s, 1 − s) the error in the interior tail at 1 − s is at most eh + 2δ/(sh²). This handles threshold atoms explicitly. No constant is claimed optimal in these estimates.

The equality argument uses linear ball volume to extract a geodesic interval, followed by the sign-preserving double cover and a parity argument for atoms of the second derivative. These geometric steps require separate review. They do not establish the uniform inverse theorem for varying groups.

## The constant eight

A preferred product occurs on at least one of any two successive edges of a semicircle sequence. The real triangle inequality retains this information without dividing by intermediate signs. The result keeps the sign of the fourth lag. At rotation 1/10 the example has first discrepancy 1/10, second lag zero and fourth lag 1/5. Splitting the sectors and reversing one invariant residue class makes the example centred. Irrational approximants give sharpness in totally ergodic systems by continuity. Only the original forty-sector sums and the universal estimate are asserted as Lean proofs.

## A different average in Section 9

The fixed nonzero-coordinate average of the paper has second Walsh eigenvalue 1/25. Its stated optimality for that average is consistent with the improvement. Allowing individual zero coordinates and conditioning away the all-zero shift first gives the gain 1/(6ʳ − 1). A correlated choice reaches the optimal gain α/(1 − α), with α = (2ᵐ(3/8)ʳ + (−1/4)ʳ)/(2ᵐ + 1) and m the largest odd integer at most r.

The new lower bound is 7/300 − 2μ²/15 + (2/15)(v − μ²)α/(1 − α), truncated at zero, for mean μ and second moment v. This gives at least 7/300 for every centred profile. Optimality applies to the averaged noise guarantee. Additional structure in the other six functions may still improve the full defect. The independent fifth-torsion coordinate hypothesis is retained.

## Exact checks outside Lean

The [diagnostics](diagnostics.json) compare the complete standard output of all four archived Python replays byte for byte. The independent and primary C++ sweeps were also compiled and rerun for all three central types, representing 2³⁰ assignments per type per verifier after symmetries. The six table contents agree with the archive after dropping only elapsed seconds. The replay checks 36 witnesses on all 25 pairs. The general finite condition is 6N + n + S² ≥ 21. Omitting the S² correction and imposing the balanced-sector margin on constant profiles would be invalid.

Additional rational checks cover the centred example, nine nearby rotations and the recovered optimal averaging weights through dimension 64. Every degree is checked again in the original variable through dimension 12. No empirical search is used in the induction in Lean.

## Remaining formalization costs

A direct kernel replay of six billion represented sign assignments is a poor fit for this entry. A smaller reflection proof could certify lower bounds on each restricted row before branching on the two remaining sign products. It must verify the symmetry reductions and preserve the distinction between constant, one-minority and two-minority central tables. The current computation is separate evidence.

The group metric argument would require the quotient topology, local lifts, descent of a measurable sign, and the exact jump measure. A formal alternative is to construct the circle chart directly from minimal sumsets and to count jumps using finite differences. The varying-group inverse problem additionally needs uniform control of near-minimal sumsets or Fourier compactness. These are distinct obstacles even after exact rigidity. At this stage there is no full counter-review or bibliographic refresh of the article.
