# Attribution and licensing

## The published mathematics

- **A. V. Smirnov** constructed the twenty-term degeneration that proves the upper bound. The Lean coefficients are transcribed from Table 6 of *The bilinear complexity and practical algorithms for matrix multiplication* (2013). Its output factor is transposed to match the catalogue’s tensor coordinates. [Smirnov, Table 6](https://www.mathnet.ru/eng/zvmmf9955)
- **J. M. Landsberg and N. Ryder** give a geometric account and a tensor-factor transcription in §10 of *On the geometry of border rank algorithms for $n\times2$ by $2\times2$ matrix multiplication*. This archive compares that transcription with Smirnov’s table and records six row corrections. [arXiv:1509.08323](https://arxiv.org/abs/1509.08323) · [Comparison](docs/ERRATA_AND_BUGS.md)
- **W. Buczyńska and J. Buczyński** developed the border-apolarity framework in *Apolarity, border rank and multigraded Hilbert scheme*. It supplies the underlying method for the lower bound. [arXiv:1910.01944](https://arxiv.org/abs/1910.01944)
- **A. Conner, A. Harper and J. M. Landsberg** proved the lower bound of 17 in *New lower bounds for matrix multiplication and $\operatorname{det}_3$*, *Forum of Mathematics, Pi* **11** (2023), e17. The pair and triple tests, application to matrix multiplication, and published Sage inputs come from their work. The numerical experiments here independently implement the enumeration and rank checks. [Journal article](https://www.cambridge.org/core/journals/forum-of-mathematics-pi/article/new-lower-bounds-for-matrix-multiplication-and-operatorname-det3/170334CE1BE6A9604BD4D941258326F3) · [arXiv:1911.07981](https://arxiv.org/abs/1911.07981) · [Authors’ Sage code](https://people.tamu.edu/~jml/borderapolarity.sage) · [Tensor and representation data](https://people.tamu.edu/~jml/M3.sage)

## The formal statement and the submission

**Left to Solve** hosts the catalogue and verification infrastructure. **@kjzj9xc5nh-gif** contributed the Lean statement of the published bracket in PR #86398. The catalogue credits Marcello Pichini’s AI Science Tracker for collecting the question. **@jbasdekis7** contributed the Lean proof in PR #217860 using Codex. The submitted file retains its original attribution header. The modular source, documentation and numerical replays accompany that formalization. [Left to Solve](https://lefttosolve.com/p/aist-border-rank-3x3-matrix-multiplication) · [Statement PR #86398](https://github.com/lefttosolve2/open-math-agents/pull/86398) · [Proof PR #217860](https://github.com/lefttosolve2/open-math-agents/pull/217860)

The compiler and mathematical library are the work of the Lean and mathlib communities. Google DeepMind’s Formal Conjectures project supplies the pinned Lake environment. [Lean](https://github.com/leanprover/lean4) · [Pinned mathlib](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474) · [Pinned Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53)

## License and source material

Left to Solve (https://lefttosolve.com)  
Copyright 2026 Guillaume Baud and the Left to Solve contributors.

The upstream notice licenses the Lean files in `proofs/` and `statements/` under the Apache License, Version 2.0. This archive includes that license and uses it for its own Lean sources, documentation and Python implementations. The numerical inputs represent published mathematical formulas and sparse matrix entries. The linked papers and Sage programs retain their authors’ own terms. [Apache License 2.0](LICENSE) · [Upstream notice](https://github.com/lefttosolve2/open-math-agents/blob/1f8e584e78fcf8faf6338bfea8edaebcd04bbb55/NOTICE) · [Contribution terms](https://github.com/lefttosolve2/open-math-agents/blob/1f8e584e78fcf8faf6338bfea8edaebcd04bbb55/CONTRIBUTING.md)
