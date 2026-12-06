# Lean audit

The published bracket is formalized as `HasBorderRankLE 20 ∧ ¬ HasBorderRankLE 16`. The prerequisite file defines rank by sums of complex decomposable tensors and border rank by topological closure. The declaration `OMA.solution` supplies its own proof of the catalogue proposition. [Submitted proof](../proof/aist-border-rank-3x3-matrix-multiplication.lean) · [Pinned statement](../proof/statements/aist-border-rank-3x3-matrix-multiplication.lean)

## Verification record

| Item | Release measurement |
| --- | --- |
| Exact PR file | 200,342 raw UTF-8 bytes, SHA-256 `aa7c12ceab3d5161182bb024a223bc92162e214ade56c364d91a496aa5b9d4c8` |
| PR head and Git blob | `1f8e584e78fcf8faf6338bfea8edaebcd04bbb55` and `40cabc4e4e583af0feb86c47ea5ed4fc91a2100d` |
| Upstream statement | 3,213 bytes, SHA-256 `81e3a355daa7e8c995c674025c711d30f3feb6cd3259e43a0137fcd2a49d9850` |
| Compiler | Lean 4.33.1, commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6` |
| Formal Conjectures | `9097e2f90e66d2f6244209cb1c07f7120d17ec53` |
| mathlib | `0df444a360eaa60ab8c11dca51a86af692955474` |
| Independent strict build | 172.167 s |
| Separate type and axiom driver | 44.520 s. The exact type agrees by `rfl`. The report is `[propext, Classical.choice, Quot.sound]` |
| Unmodified OMA tools | Zero lint findings. Stock `oma.sh check` returned `accepted` in 310.97 s including prerequisite preparation |
| Upstream CI | `check-proof` job `check` passed in 2m 34s on the submitted head |

The standalone archive replay on December 6, 2026 compiled the exact proof in **75.125 s** and the separate driver in **29.032 s**. Compiling the pinned statement with a cold mathlib cache took another 637.531 s. The driver reproduced the archived axiom report.

The original compiler wall time, the end-to-end stock checker and hosted CI measure different runs. The portable harness starts a fresh Lean process for the submission and another for the driver. It applies `-DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true` to both. The immutable catalogue statement contains a placeholder in its own `main`, so the harness builds that prerequisite separately. The driver checks the type by definitional equality, inhabits it with `OMA.solution`, and checks the exact output of `#print axioms OMA.solution`. An accidental use of the upstream placeholder would introduce `sorryAx` and fail that audit. [Separate driver](../verification/RootAudit.lean) · [Axiom output](../verification/root-axioms.txt) · [Official verdict](../verification/official-verdict.json) · [CI job](https://github.com/lefttosolve2/open-math-agents/actions/runs/47714340383/job/146286999249)

## Reading the modular proof

The 46 source files retain the imports and names used during development. The order file supplies a topological ordering. For each module the archive verifier checks its local dependencies, removes its imports and wraps the remaining body in a Lean `section`. With the release header, these bodies reproduce the submitted file byte for byte. [Module order](../proof/modules/order.txt) · [Verifier](../verification/verify.py)

| Part | Main declarations or source |
| --- | --- |
| Upper bound | `Smirnov.upper` verifies integer coefficient convolutions and takes the limit of a twenty-term tensor. [Upper.lean](../proof/modules/Upper.lean) |
| Generic rank-16 approximation | `BR.feasible_of_borderRankLE` uses ten simultaneously nonvanishing minors and compactness of orthonormal frames. [Generic construction](../proof/modules/BRGenericRoot.lean) · [Frame compactness](../proof/modules/BRLimitFrames.lean) · [Feasibility at the limit](../proof/modules/BRLimits.lean) |
| Triangular symmetry | `BR.fix_B_first` handles the three shears and three diagonal scalings of one factor. Rotating twice covers the other factors. The polynomial frame lemma works along every complex affine sequence $an+b$ for $a\ne0$. [Polynomial limits](../proof/modules/BRLaurentPlane.lean) · [Six-step theorem](../proof/modules/BRBorel.lean) |
| Grid necessity | `BR.Grid.necessary` uses weight separation, the traceless diagonal plane, two commutator tests from the shears at $t=\pm1$, and inclusions between neighboring cells. [Weights and commutators](../proof/modules/GridWeights.lean) · [Grid classification](../proof/modules/GridClassification.lean) |
| Pair dimensions | `BR.Wedge.finrank_kerA` and `finrank_kerB` identify the literal exterior-square kernels with the scalar counts on a complex grid. The counts use three-coordinate diagonal projections. [Tensor maps](../proof/modules/BRWedge.lean) · [Kernel dimension theorems](../proof/modules/BRWedgeCounts.lean) |
| Finite filter | The scalar filter removes 111 of 119 discrete profiles and all 13 one-parameter families on their four strata. One kernel decision compares the survivors with the eight candidate boards. [Enumeration](../proof/modules/BRFiniteEnum.lean) · [Filter](../proof/modules/BRFiniteFilter.lean) |
| Universal triple obstruction | `intersection_finrank_le` and `BR.joint_finrank_le` bound the surviving joint space by 15. Feasibility would give dimension at least 16. [Graph proof](../proof/modules/CoordinateGate.lean) · [Tensor bridge](../proof/modules/BRJoin.lean) · [Lower bound](../proof/modules/BRLower.lean) |

## The 16-byte witness and the kernel proof

The degree-$(1,1,1)$ multiplication map has 729 rows. A coordinate unit gives an edge to a ground vertex, and a coordinate difference gives an edge between its two rows. The common graph grounds 684 rows and supplies a connected tree on 27 more rows, yielding 26 independent differences. Four first-slot coordinates then give $684+26+4=714>713$ for every ordered triple. The binary witness packs a six-byte tree selection, eight bytes of row indices and two bytes assigning the eight first-slot candidates to three witness groups. [Binary witness](../experiments/apolarity/compact_certificate.bin) · [Decoder and verifier](../experiments/apolarity/compact_witness.py)

Lean proves the dual dimension bound using its own packed parent, component and coordinate data. It verifies graph edges, paths to component representatives, and four additional vanishing coordinates. This gives an injection into 15 free coordinates. The binary is an independent replay of the same universal obstruction. Direct integer elimination on the 512 original matrices gives the stronger sample-specific ranks 718–727, across 176 cyclic orbits. [Coordinate data](../proof/modules/CoordinateData.lean) · [Direct rank computation](../experiments/apolarity/triple_tests.py) · [Derivation, §7](DERIVATION.md#7-a-rank-714-witness-for-every-ordered-triple)

## Feasibility measurements before integration

The original weight-block benchmark used the unique cyclic class of rank 718 and sampled both pair maps. A source-indexed control checked 1,376 entries across three blocks. The full-triple arithmetic ran in 27.186 s. A combined 38,659-byte fixture with selected minor checks and geometric lemmas compiled in 75.639 s. Repeating the 12,109-byte full block records for all 176 cyclic classes would have used 2,131,184 bytes before the rest of the proof.

The planning estimate was 463,303 bytes and 1,287 seconds including reserve. The integrated proof uses one three-coordinate pair formula, one six-step Borel argument and one graph theorem for all triples. Its measured size and time appear in the release record above.

## Replaying the stock OMA verdict

The portable archive verifier uses only the pinned Lean environment. To reproduce the additional historical board check on Linux, prepare a disposable Formal Conjectures checkout using the README commands. The stock checker stages files in that checkout. From the archive root, obtain the board tools at the release-check revision in a fresh sibling directory.

```sh
git clone --filter=blob:none --no-checkout https://github.com/lefttosolve2/open-math-agents.git ../oma-replay
git -C ../oma-replay sparse-checkout set --no-cone '/tools/' '/data/' '/.gitignore' '/statements/aist-border-rank-3x3-matrix-multiplication.lean'
git -C ../oma-replay checkout --detach bc4d390f5cb2142badbacf77f3b84079e3a76053
mkdir -p ../oma-replay/proofs
cp proof/aist-border-rank-3x3-matrix-multiplication.lean ../oma-replay/proofs/
cd ../oma-replay
python3 -I tools/lint.py proofs/aist-border-rank-3x3-matrix-multiplication.lean data/catalog.json
OMA_FC="$(cd ../formal-conjectures && pwd)" bash tools/oma.sh check aist-border-rank-3x3-matrix-multiplication
```

The linter reports an empty `errors` array and the checker writes `"verdict": "accepted"` into `.oma/verdict.json`. [Checker revision](https://github.com/lefttosolve2/open-math-agents/tree/bc4d390f5cb2142badbacf77f3b84079e3a76053/tools) · [Archived verdict](../verification/official-verdict.json)
