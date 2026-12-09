# Source corrections and independent checks

## Smirnov’s twenty terms as reproduced by Landsberg and Ryder

Smirnov’s original Table 6 prints the factors in the order $\gamma,\alpha,\beta$. The coordinate convention here reads $\alpha$ and $\beta$ row by row and transposes $\gamma$ to obtain the third factor. To compare with §10 of Landsberg and Ryder, pull the lowest power of $t$ out of each factor and into the prefactor of its row. The following changes use §10’s own outer power of $t$ and one-based indices. [Smirnov (2013), Table 6](https://www.mathnet.ru/eng/zvmmf9955) · [Landsberg–Ryder, §10](https://ar5iv.labs.arxiv.org/html/1509.08323#S10)

| Row | Printed in §10 | Agrees with Table 6 |
| ---: | --- | --- |
| 1 | $-t^6 x^1_3$ | $-t^5 x^1_3$ |
| 3 | $(t^2-t^6)z^1_2$ | $(t^3-t^6)z^1_2$ |
| 6 | $t^4 y^1_2$ | $t^4 y^1_3$ |
| 7 | Third factor $-z^1_1$ | Third factor $-z^1_1+t^2 z^1_3$ |
| 12 | $t^2 z^1_2$ | $t^3 z^1_2$ |
| 16 | $y^3_2$ | $y^3_1$ |

Each of the 729 coordinates has seven checks, for the coefficients of $t^{-6}$ through $t^0$. The §10 transcription as printed fails 29 pole checks and 14 constant-term checks. For example, the coefficient of $t^{-6}$ at the triple of indices $(2,1),(3,1),(2,1)$ is $-1$ and must vanish. After the six changes, all 20 normalized factor triples agree with Table 6, including their positive-degree expansions. All 5,103 coefficient checks pass. The constant term contains the 27 multiplication cycles. [Table data](../experiments/upper/source/table6.txt) · [§10 formula data](../experiments/upper/source/section10.tex) · [Verifier](../experiments/upper/verify.py)

## Two bugs in the published Sage implementation

Line numbers refer to the authors’ publicly posted `borderapolarity.sage`, SHA-256 `69e3daea417b0589d6869602a8b53d702cf2e79c5b8396917e70f1e2792e0811`. The independent Python computation implements the two corrections below. [Conner–Harper–Landsberg, §6](https://arxiv.org/abs/1911.07981) · [Published Sage implementation](https://people.tamu.edu/~jml/borderapolarity.sage) · [Matrix input](https://people.tamu.edu/~jml/M3.sage)

| Lines | Behavior in the published file | Correction and effect on this input |
| --- | --- | --- |
| 51–52 | The successful degree-$(1,1,1)$ branch appends `W` to `cand110`. The function returns `cand111` as its list of surviving triples, so that list stays empty even if a triple passes. | Append `W` to `cand111`. Direct exact elimination on all 512 matrices gives ranks 718–727, each above 713. The corrected test therefore also returns zero surviving triples. |
| 200–203 | The incoming-edge block computes `cokdim` for the current subset but adds the earlier outgoing-edge variable `kdim` to the inequality. The sum on line 203 also unpacks each incoming edge as `_,q,xr` where line 201 uses `q,_,xr`, so `q` is the current vertex and the inequality holds trivially. | Add `cokdim` and unpack as `q,_,xr`. All 206 incoming subsets of size at least two have cokernel dimension zero for this representation. The grid enumeration independently enforces the raising and inclusion rules. |

The numerical input is archived as sparse matrix data. To compare it with the authors’ literal input, put their two source files in one directory and pass that directory to the optional source check. The digest of `M3.sage` is `70ef83b2b608f5bdf4759b36e0559308153a89e843258cde3557407f903c3e32`. [Numeric source comparison](../experiments/apolarity/source_check.py) · [Direct triple ranks](../experiments/apolarity/triple_tests.py)

```sh
python experiments/upper/verify.py
python experiments/apolarity/verify.py
python experiments/apolarity/verify.py --sage-sources ../sage-sources
```
