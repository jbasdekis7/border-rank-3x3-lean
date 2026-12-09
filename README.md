# The border rank of 3 × 3 matrix multiplication in Lean 4

[![Upstream PR 217860 MERGED](https://img.shields.io/badge/Upstream_PR_217860-MERGED-8250df)](https://github.com/lefttosolve2/open-math-agents/pull/217860) [![check-proof passed in 2m 34s](https://img.shields.io/badge/check--proof-passed_in_2m_34s-1a7f37)](https://github.com/lefttosolve2/open-math-agents/actions/runs/47714340383/job/146286999249) [![DOI 10.6084/m9.figshare.35259685](https://img.shields.io/badge/DOI-10.6084%2Fm9.figshare.35259685-0969da)](https://doi.org/10.6084/m9.figshare.35259685)

The usual formula for multiplying two $3\times3$ matrices uses 27 scalar multiplications. Each of the nine output entries is a sum of three products. A bilinear algorithm can instead multiply selected linear combinations of the inputs and reuse those products across several outputs. **Border rank** asks how few such products suffice if a family of algorithms is allowed to approach the correct answer arbitrarily closely in every coefficient. The individual factors may grow as the parameter tends to zero while their sum converges.

This repository formalizes the **published bracket** for the matrix multiplication tensor $M=\langle3,3,3\rangle$ over the complex numbers.

$$
17 \le \underline{R}(M) \le 20.
$$

Smirnov’s construction approaches $M$ with twenty products. Conner, Harper and Landsberg proved that sixteen cannot suffice, using border apolarity. **The exact value remains open** among $\{17,18,19,20\}$. The Lean theorem is `OMA.solution : HasBorderRankLE 20 ∧ ¬ HasBorderRankLE 16` in the catalogue’s notation. [Pinned statement](proof/statements/aist-border-rank-3x3-matrix-multiplication.lean) · [Submitted proof](proof/aist-border-rank-3x3-matrix-multiplication.lean) · [Left to Solve problem](https://lefttosolve.com/p/aist-border-rank-3x3-matrix-multiplication)

## Inside the proof

| Step | What Lean checks |
| --- | --- |
| Twenty-term degeneration | Integer polynomial arithmetic verifies every negative-power cancellation and every constant term in the 729 coordinates. Continuity of the resulting polynomial tensor gives the limit. [Smirnov upper bound](proof/modules/Upper.lean) |
| From a limit to a fixed triple | Assuming border rank at most 16, one perturbation makes ten evaluation minors nonzero. Compactness of orthonormal frames on a Stiefel manifold produces three compatible limiting planes. One six-step Borel reduction fixes the triangular symmetries of a single factor. Cyclic permutation applies it to all three, using sequences $an+b$ with $a\ne0$. The construction is scheme-free. [Frame limits](proof/modules/BRLimits.lean) · [Cyclic normalization](proof/modules/BRBorel.lean) |
| From 132 profiles to eight | Evaluating two elementary shears at $t=1$ and $t=-1$ extracts the commutator conditions. The three-coordinate formulas $H(P)$ and $D(P,S)$ give the exterior-square kernel dimensions on the generic diagonal stratum and $[1:2]$, $[2:1]$, $[1:-1]$. The pair tests eliminate 111 discrete profiles and every stratum of all 13 projective families. [Kernel dimensions](proof/modules/BRWedgeCounts.lean) · [Finite filter](proof/modules/BRFiniteFilter.lean) |
| One obstruction for all 512 triples | The incidence graph supplies 710 common independent vectors and four more from the first pair, whichever of the eight candidates it is. Thus **$710+4=714>713$**, contradicting the rank cap. A **16-byte witness** encodes the tree and row choices for an independent replay. Lean checks the equivalent bound of 15 on the dual joint space. [Graph theorem](proof/modules/CoordinateGate.lean) · [Tensor bridge](proof/modules/BRJoin.lean) · [Binary witness](experiments/apolarity/compact_certificate.bin) |

## Prior art and attribution

- **A. V. Smirnov (2013)** supplied the upper bound and the twenty Laurent-polynomial triples in Table 6. **J. M. Landsberg and N. Ryder** analyze the construction and reproduce its factors in §10. [Smirnov, Table 6](https://www.mathnet.ru/eng/zvmmf9955) · [Landsberg–Ryder, arXiv:1509.08323](https://arxiv.org/abs/1509.08323)
- **W. Buczyńska and J. Buczyński** developed border apolarity. **A. Conner, A. Harper and J. M. Landsberg** applied it to prove the lower bound of 17 in *Forum of Mathematics, Pi* **11** (2023), e17. [Buczyńska–Buczyński, arXiv:1910.01944](https://arxiv.org/abs/1910.01944) · [Conner–Harper–Landsberg, arXiv:1911.07981](https://arxiv.org/abs/1911.07981)
- **@kjzj9xc5nh-gif** contributed the catalogue statement to **Left to Solve**. **@jbasdekis7** contributed this Lean formalization. [Statement PR #86398](https://github.com/lefttosolve2/open-math-agents/pull/86398) · [Proof PR #217860](https://github.com/lefttosolve2/open-math-agents/pull/217860) · [Full attribution](NOTICE.md)

## Source corrections

**Six corrections in Landsberg–Ryder §10.** Row numbers and one-based indices below use that section’s notation and keep its outer power of $t$. Transposing Smirnov’s output factor puts both tables in the same coordinate convention. [Source comparison and reproduction](docs/ERRATA_AND_BUGS.md)

| Row | Printed term or factor | Corrected from Smirnov’s Table 6 |
| ---: | --- | --- |
| 1 | $-t^6 x^1_3$ | $-t^5 x^1_3$ |
| 3 | $(t^2-t^6)z^1_2$ | $(t^3-t^6)z^1_2$ |
| 6 | $t^4 y^1_2$ | $t^4 y^1_3$ |
| 7 | $-z^1_1$ | $-z^1_1+t^2z^1_3$ |
| 12 | $t^2 z^1_2$ | $t^3 z^1_2$ |
| 16 | $y^3_2$ | $y^3_1$ |

The printed transcription fails 43 coefficient checks. After these six corrections, all 5,103 checks pass and all twenty normalized triples match the original table. [Integer verifier](experiments/upper/verify.py)

**Two repairs in the independent replay of `borderapolarity.sage`.**

- **Lines 51–52.** A successful degree-$(1,1,1)$ matrix belongs in `cand111`. The published branch appends it to `cand110`, leaving the returned triple list empty. Computing the ranks of all 512 matrices directly gives 718–727, so every triple genuinely fails. [Direct rank test](experiments/apolarity/triple_tests.py)
- **Lines 200–203.** The incoming-edge constraint needs the just-computed cokernel dimension `cokdim`. The published expression uses `kdim` from the outgoing-edge loop. All 206 relevant incoming subsets have zero cokernel for this input. [Source and cokernel check](experiments/apolarity/source_check.py) · [Authors’ Sage file](https://people.tamu.edu/~jml/borderapolarity.sage)

## Verification record

**MERGED — the proof was merged into upstream `main` on 2026-12-07 09:47:37 UTC.** CI check-proof passed in 2m 34s. The file on upstream `main` is byte-identical to the submitted file in this repository (Git blob `40cabc4e4e583af0feb86c47ea5ed4fc91a2100d`). [PR #217860](https://github.com/lefttosolve2/open-math-agents/pull/217860) · [Merge commit `8663eef`](https://github.com/lefttosolve2/open-math-agents/commit/8663eef5cf22c09ccd2a1b17e2e24bda8ec5f165) · [Merged proof](https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/aist-border-rank-3x3-matrix-multiplication.lean)

| Check | Result |
| --- | --- |
| Submitted UTF-8 file | **200,342 raw bytes** |
| SHA-256 | `aa7c12ceab3d5161182bb024a223bc92162e214ade56c364d91a496aa5b9d4c8` |
| Independent strict Lean 4.33.1 build | **172.167 s** |
| Separate exact-type and axiom audit | **44.520 s**, exactly `[propext, Classical.choice, Quot.sound]` |
| Stock OMA checks | Zero lint findings and an `accepted` verdict |
| Upstream `check-proof` CI | **2m 34s**, passed |

The strict build used `-DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true`. The separate driver verifies the precise upstream type by definitional equality and prints the theorem’s transitive axioms. [Lean audit](docs/LEAN_AUDIT.md) · [Separate driver](verification/RootAudit.lean) · [Official verdict](verification/official-verdict.json) · [Hosted CI job](https://github.com/lefttosolve2/open-math-agents/actions/runs/47714340383/job/146286999249)

## Reproduce

The finite experiments and source comparison run offline with Python 3.12 and its standard library. From the archive root, run the following commands.

```sh
python verification/verify.py --sources-only
python experiments/upper/verify.py
python experiments/apolarity/verify.py
python experiments/apolarity/compact_witness.py
```

For the kernel check, install Git, Python and [Elan](https://github.com/leanprover/elan), with `lake` on your `PATH`. Prepare a fresh sibling checkout of Formal Conjectures. Its toolchain selects Lean 4.33.1 and its manifest pins mathlib.

```sh
git clone https://github.com/google-deepmind/formal-conjectures.git ../formal-conjectures
git -C ../formal-conjectures checkout --detach 9097e2f90e66d2f6244209cb1c07f7120d17ec53
cd ../formal-conjectures
lake exe cache get
lake build +Mathlib
cd ../border-rank-3x3-lean
python verification/verify.py --formal-conjectures ../formal-conjectures
```

The harness checks the statement and proof digests, reproduces the submitted bytes from all 46 module bodies, checks the dependency revisions, and builds the exact file and its audit in a fresh temporary directory. A successful run prints `Exact upstream type and all three standard axioms verified.`

## Repository map

| Directory | Contents |
| --- | --- |
| [proof/](proof/) | Exact submitted file, pinned [catalogue statement](proof/statements/) and [46 readable Lean modules](proof/modules/) in [dependency order](proof/modules/order.txt). |
| [docs/](docs/) | [Mathematical derivation](docs/DERIVATION.md), [Lean audit](docs/LEAN_AUDIT.md), and [source errata](docs/ERRATA_AND_BUGS.md). |
| [experiments/](experiments/) | Integer Laurent expansion, fixed-plane enumeration, direct triple ranks and compact incidence witness. |
| [verification/](verification/) | Cross-platform verifier, separate Lean driver, axiom report and stock OMA verdict. |

## How to cite

Release v1.0.0 is archived on Figshare with a permanent DOI.

> Basdekis, James (2026). *Lean 4 formalization of the complex border rank bracket 17 ≤ R̲(⟨3,3,3⟩) ≤ 20 for 3×3 matrix multiplication* (v1.0.0). figshare. Software. https://doi.org/10.6084/m9.figshare.35259685

Machine-readable metadata is in [CITATION.cff](CITATION.cff). Please also cite the papers this formalizes, listed under [Prior art and attribution](#prior-art-and-attribution).

The archive uses the Apache License, Version 2.0. [License](LICENSE) · [Attribution and source provenance](NOTICE.md)
