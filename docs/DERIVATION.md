# Deriving the border-rank bounds for 3 × 3 matrix multiplication

The matrix multiplication tensor $M=\sum_{i,j,k}e_{ij}\otimes e_{jk}\otimes e_{ki}$ records which products of entries contribute to each output. Its complex border rank is the least number of simple tensors whose sums can approach $M$ in all 729 coordinates. The published bounds are $17\le\underline R(M)\le20$. The exact value remains open. [Catalogue statement](../proof/statements/aist-border-rank-3x3-matrix-multiplication.lean)

## Smirnov’s upper bound

Table 6 lists twenty triples of Laurent-polynomial matrices. Read the input matrices in row order and transpose the output matrix to match the index $e_{ki}$. Multiply each of the three factors by $t^2$. The product acquires a common factor $t^6$, and the sum becomes a tensor of ordinary polynomials. For each coordinate $p,q,s$, integer convolution gives zero coefficients in degrees 0 through 5. In degree 6 it gives one on the 27 cycles and zero elsewhere. Dividing by $t^6$ therefore leaves a polynomial tensor $Q(t)$ with $Q(0)=M$. For $t\ne0$ the division can be absorbed into one factor of each of the twenty simple tensors. Continuity at zero gives the upper bound. [Smirnov, Table 6](https://www.mathnet.ru/eng/zvmmf9955) · [Lean proof](../proof/modules/Upper.lean) · [Coordinate check and six transcription corrections](ERRATA_AND_BUGS.md)

## Overview of the lower bound

Conner, Harper and Landsberg use the border-apolarity framework of Buczyńska and Buczyński. Assuming border rank at most 16 produces three 16-dimensional pair spaces satisfying seven rank inequalities. After taking a Borel-fixed triple, the first six inequalities leave eight choices per pair. The last inequality requires rank at most 713. A common image of dimension 710 and four more independent coordinates force rank at least 714 for every triple. Direct integer elimination gives ranks 718 through 727 in the 512 ordered cases. Sections 1–7 give the argument in coordinates. The Python experiments reproduce its finite computations, and Lean checks the implication from the original closure hypothesis through the final contradiction. [Conner–Harper–Landsberg, §§3–6](https://arxiv.org/abs/1911.07981) · [Buczyńska–Buczyński](https://arxiv.org/abs/1910.01944) · [Lower-bound theorem](../proof/modules/BRLower.lean)

## 1. One perturbation works for all ten ranks

Write $A,B,C=\mathbb C^9$ in their prescribed pair-index bases. Flatten each pair $(i,j)$ to $3i+j$, with indices starting at zero. Let $M=\sum_{i,j,k}e_{ij}\otimes e_{jk}\otimes e_{ki}$. All perpendiculars on algebraic tensor spaces below are annihilators for the complex **bilinear** coordinate pairing.

Membership in the closure in the pinned statement gives, for each $n\ge1$, a tensor $T_n$ within $1/n$ of $M$ in any fixed Euclidean norm, together with 16 triples of vectors whose simple tensors sum to $T_n$. This follows by choosing a point of the rank set in each ball. A zero vector, a repeated summand, an ill-conditioned decomposition or unbounded factors are all allowed.

Choose one fixed tuple indexed by $u,v=0,1,2,3$. Its factors are $e_u,e_v,e_{(u+v)\bmod4}$ in the three nine-dimensional bases. Any two of the three labels recover $u,v$. In each of the degrees

$$
 110,\ 101,\ 011,\quad 210,\ 120,\ 201,\ 102,\ 021,\ 012,\quad 111,
$$

the 16 evaluation rows on ordinary multihomogeneous coordinate monomials therefore contain a $16\times16$ identity minor. In each selected row use the monomial supported on that tuple's nonzero coordinates, with exponents from the degree. Distinctness follows from the two labels occurring with positive degree. This verifies all three bilinear evaluation ranks, all six repeated-factor cubic ranks and the trilinear rank simultaneously.

Fix $n$. Interpolate **each factor vector** by $(1-z)v_n+zv_*$ using the same $z$ everywhere. Each of these ten selected determinants is a complex polynomial in $z$ nonzero at $1$. The union of its finite root sets is finite. The sum-of-products tensor of the interpolated tuple is continuous and equals $T_n$ at $z=0$. There exists $\delta_n>0$ on which the distance to $T_n$ is less than $1/n$. Choose a real $z_n$ in $0<z_n<\min(\delta_n,1/n)$ outside the finite union. This gives tensors $T'_n\to M$, with error less than $2/n$, having all ten evaluation ranks exactly 16. The choice of $\delta_n$ depends on the factors of the particular decomposition. It does not require bounds on them. [Pinned coordinates and definition of closure](../proof/statements/aist-border-rank-3x3-matrix-multiplication.lean) · [Identity-minor check](../experiments/apolarity/source_check.py)

## 2. Three limiting subspaces and seven inequalities

For each perturbed tuple let $E_{AB,n}=\operatorname{span}\{a_l\otimes b_l\}_{l=1}^{16}$, and take the corresponding $E_{BC,n},E_{CA,n}$ in cyclic order. Reverse the factors in $CA$ wherever an $AC$ ordering is wanted. Their dimensions are 16 by the bilinear tests. Choose orthonormal basis columns $U_{P,n}\in\mathbb C^{81\times16}$ separately in each pair $P$. The equations $U^*U=I$ cut out a closed set, and every entry has modulus at most one. Finite-dimensional Heine–Borel and sequential compactness of the product give a **single** subsequence with all three matrices convergent. Its limits are again orthonormal frames. Write $E_P=\operatorname{im}U_P$ and $F_P=E_P^\circ$.

The primal projector is $P(U)=UU^*$. In algebraic dual coordinates the projector onto $F_P=\ker U^T$ is

$$
 Q(U)=I-\overline U U^T.
$$

Indeed $U^T\overline U=I$, $U^TQ=0$ and $Qv=v$ on $\ker U^T$. These projectors depend continuously on the frame. For every coordinate functional on the omitted factor, contracting $T'_n$ gives a vector in $E_{P,n}$ by its decomposition. Passing the identities $P(U_{P,n})\operatorname{contract}(T'_n)=\operatorname{contract}(T'_n)$ to the limit yields $M(C^*)\subset E_{AB}$, and the two cyclic inclusions. The nine $AB$ slices $\sum_j e_{ij}\otimes e_{jk}$ for fixed $i,k$ have disjoint supports and are independent.

Regard a vector in $F_{AB,n}$ as a bilinear polynomial. It vanishes at every pair $(a_l,b_l)$. Multiplying by an arbitrary linear form in $A^*$ or $B^*$ still gives zero at all 16 tuples. The evaluation kernels in the two degree-three target spaces thus each contain the corresponding multiplication image. Their evaluation maps are surjective by §1. The same reasoning gives the following complete list. The last row uses the sum of all three images, since every summand vanishes on the **same** tuples.

| Degree | Multiplication image in the indicated multidegree | Target dimension | Maximum image rank |
|---|---|---:|---:|
| 210 | $A^*F_{AB}$ | 405 | 389 |
| 120 | $B^*F_{AB}$ | 405 | 389 |
| 201 | $A^*F_{CA}$ | 405 | 389 |
| 102 | $C^*F_{CA}$ | 405 | 389 |
| 021 | $B^*F_{BC}$ | 405 | 389 |
| 012 | $C^*F_{BC}$ | 405 | 389 |
| 111 | $C^*F_{AB}+A^*F_{BC}+B^*F_{CA}$ | 729 | 713 |

These bounds hold at the limit. In each pair use all 81 columns of $Q(U)$ to present its annihilator. Multiply these columns by the nine coordinate linear forms and concatenate the three sets for the last map. The matrices have fixed shape and continuous entries. Rank at most $d$ means vanishing of every $(d+1)$-minor, a closed condition. Thus rank can drop under this limit. This argument also proves closedness on Grassmannian charts. For any full-column-rank basis $X$, replace $P$ by $X(X^*X)^{-1}X^*$ and $Q$ by its dual complement $I-\overline{P}$. The inverses exist and are continuous on the chart. These same formulas handle subsequent nonunitary changes of basis.

## 3. Matrix action and 18 explicit limits

In the paper's coordinates $A=U^*\otimes V,\ B=V^*\otimes W,\ C=W^*\otimes U$. For $g=(g_U,g_V,g_W)\in GL_3(\mathbb C)^3$ the first action is $g_U^{-T}\otimes g_V$, with its two cyclic shifts on the other factors. After regrouping the three identity tensors, $M$ is fixed because $g^{-T}\otimes g$ fixes $\sum_i e^i\otimes e_i$. On every annihilator the action is the inverse transpose of the primal action. The seven multiplication maps commute with the corresponding changes of variables. Slice containments and all rank bounds are invariant.

The authors' **Sage input** takes $A=U\otimes V^*, B=V\otimes W^*, C=W\otimes U^*$ with the same coordinate tensor. The three primal actions there are $g_U\otimes g_V^{-T}$ and its cyclic shifts. On positive simple root $E_{d,d+1}$ the dual action is $-E_{d+1,d}$. Both upper-Borel conventions are equivalent by an explicit reindexing. Let $J_{i,2-i}=1$ be the reversal permutation matrix and $\phi(g)=Jg^{-T}J$ in each factor. Then $\phi$ maps upper triangular invertibles bijectively to themselves. Conjugation by $J\otimes J$ on each of $A,B,C$ takes the paper action at $g$ to the Sage action at $\phi(g)$ and preserves $M$. The computation below uses the Sage action. Its 54 Lie-action matrices, all 36 Cartan entries and all 729 tensor entries have been compared directly with the literals in the downloaded input. [Source check](../experiments/apolarity/source_check.py) · [M3.sage](https://people.tamu.edu/~jml/M3.sage)

For the first group factor, fix the three additive subgroups $I+tE_{02}$, $I+tE_{01}$ and $I+tE_{12}$ in that order, then the three individual diagonal scalings. The $02$ subgroup is central in the upper unitriangular group. The $12$ subgroup normalizes the two earlier subgroups together. Diagonals normalize the unipotent subgroup and commute with the earlier diagonal scalings. Each new limit therefore retains the symmetries already obtained. The six operations generate the upper triangular group. The other factors commute with it. Apply the same six-step theorem after each cyclic rotation of the triple to fix the three factors in turn. [Six-step normalization and cyclic reuse](../proof/modules/BRBorel.lean)

Here are explicit limits with the required dimensions. For an additive step, multiply the full-rank column basis of each plane by the appropriate tensor action. This gives a polynomial matrix $X(t)$ of generic full column rank. Even an inverse transpose of $I+tE_{ij}$ is polynomial since $E_{ij}^2=0$. If the top coefficient vectors of the columns are dependent, choose a nonzero dependence $\sum c_jv_j^{\rm top}=0$. Among its nonzero coefficients choose $c_p$ with largest column degree $d_p$. Replace column $p$ by $\sum_{c_j\ne0}(c_j/c_p)t^{d_p-d_j}X_j$. The pivot coefficient in its own column is one, so this operation is unimodular over $\mathbb C[t]$. The new column is nonzero by generic independence and its degree drops. The sum of degrees decreases until the leading vectors are independent. Dividing each column by $t^{d_j}$ for $t\ne0$ now gives a full-rank limiting basis along every complex path with $|t|\to\infty$. Do this for each of the three matrices using the same limiting $t$.

For diagonal scalings the action gives Laurent-polynomial columns. Clearing negative powers reduces their spans to the same polynomial-frame problem. Use a basis at infinity, with variable $z^{-1}$ tending to zero. The full-rank frame limit works along every $z=an+b$ with $n\in\mathbb N$, $a\ne0$ and $a,b\in\mathbb C$. Translating such a sequence by $s$ gives another one, as does multiplying it by a nonzero $s$. They have the same limiting plane. This proves invariance under the additive and multiplicative subgroups using ordinary sequences. The closed feasible conditions from §2 pass to each new limit. [Polynomial frame limit](../proof/modules/BRLaurentPlane.lean) · [Orbit limit](../proof/modules/BRBorelLimits.lean)

## 4. The complete fixed locus in a pair

Write an $AB$ coordinate as $a_{ij}\otimes b_{hk}$. For outer indices $i,k$, identify its middle entry with the matrix unit $E_{hj}$. Conjugation on the middle matrix is by $g_V$. The $i,k$ slice of $M$ is the identity matrix. Since $3$ is invertible, $\operatorname{Mat}_3=\mathbb C I\oplus\mathfrak{sl}_3$ equivariantly by trace projection. A 16-plane containing the nine slice vectors splits as their span plus its intersection with $U\otimes\mathfrak{sl}_3(V)\otimes W^*$, which has dimension seven. Each seven-plane in the quotient has exactly one preimage of dimension 16 containing the slices.

The diagonal torus splits this seven-plane into its weight spaces. For an elementary proof in these coordinates, choose a diagonal element separating the finitely many distinct weights, then use Lagrange polynomials in that element to project onto each eigenspace. A separating element exists because one can choose integral exponents separating finitely many distinct exponent vectors (avoid finitely many proper integer hyperplanes), and use positive diagonal entries that are powers of 2. Outer weights distinguish each cell $(i,s)$, where $s=2-k$. Within it the six off-diagonal matrix units have distinct nonzero weights and the traceless diagonal weight space has dimension two.

At each cell write $Z$ for its traceless subspace, $m$ for its root bitmask and $d$ for its diagonal dimension. The mask bit order from least to most significant is $01,02,10,12,20,21$, denoting $E_{hj}$. A line of diagonal matrices has homogeneous parameter $[a:b]$ and generator

$$
 H(a,b)=\operatorname{diag}(a,b-a,-b).
$$

The simple upper root conditions in the middle are exact. On a present root $E_{hj}$, commutation with $E_{l,l+1}$ gives $\delta_{l+1,h}E_{lj}-\delta_{j,l}E_{h,l+1}$. Every nonzero off-diagonal result must be present. Opposite simple roots require $H(1,0)$ or $H(0,1)$ to belong to the diagonal subspace. If the positive simple root $01$ is absent, commutation of every allowed diagonal requires $h_0=h_1$, hence $b=2a$ for a line. Absence of $12$ requires $h_1=h_2$, hence $a=2b$. For $d=0$ these last conditions hold automatically, and $d=2$ requires both positive simple roots. Lie stability suffices for group stability. On the middle tensor the conjugation by $I+tN$ is $I+t\,\mathrm{ad}(N)+(t^2/2)\,\mathrm{ad}(N)^2$. The outer factors act linearly in $t$. The Lean classification needs only necessity. For $N=E_{01}$ or $E_{12}$, subtract the conjugated matrices at $t=1$ and $t=-1$. The difference is $2(NX-XN)$. Both matrices belong to the fixed space, so their difference divided by two belongs to it. [Commutator extraction](../proof/modules/GridWeights.lean)

The following table is the result of testing exactly $64\cdot3$ local mask/dimension choices, after dropping dimensions exceeding seven. A dash means the diagonal has dimension zero or two.

| Local ID | Root mask | $d$ | Allowed line | $\dim Z$ |
|---:|---:|---:|---|---:|
| 0 | 0 | 0 | — | 0 |
| 1 | 2 | 0 | — | 1 |
| 2 | 3 | 0 | — | 2 |
| 3 | 3 | 1 | $[2:1]$ | 3 |
| 4 | 10 | 0 | — | 2 |
| 5 | 10 | 1 | $[1:2]$ | 3 |
| 6 | 11 | 0 | — | 3 |
| 7 | 11 | 1 | all $\mathbb P^1$ | 4 |
| 8 | 11 | 2 | — | 5 |
| 9 | 15 | 1 | $[1:0]$ | 5 |
| 10 | 15 | 2 | — | 6 |
| 11 | 43 | 1 | $[0:1]$ | 5 |
| 12 | 43 | 2 | — | 6 |
| 13 | 47 | 2 | — | 7 |

Upper unipotents in $U$ send row $i$ towards $i-1$. In $W^*$ they send $k$ towards $k+1$ with a minus sign, hence $s$ towards $s-1$. The outer constraints are therefore exactly $Z_{i,s}\subset Z_{i-1,s}$ and $Z_{i,s}\subset Z_{i,s-1}$ wherever the neighbor exists. Mask containment and the corresponding inequalities of $d$ suffice except when both diagonal spaces are lines, when their parameters must coincide. In a row-major depth-first enumeration choose any of the 14 local entries fitting each already specified north and west neighbor, subtract its dimension from the remaining total and retain grids with total seven. Within each connected component of adjacent lines equate their parameters and impose its fixed values. Two inconsistent values eliminate the component. One fixed value determines the line, and an unrestricted component contributes one independent $\mathbb P^1$. This construction is necessary by the torus and raising rules and sufficient by the generation of the Borel in §3. Row-major recursion exhausts every grid exactly once.

This gives **132 distinct weight assignments**. Of these **119 determine a single seven-plane** and **13 give one full projective line each**. Every free component consists solely of cell $(0,0)$. Grid counts grouped by the three row dimension totals are $30,24,17,17,16,13,9,6$ respectively for $(5,2,0),(7,0,0),(4,2,1),(6,1,0),(4,3,0),(5,1,1),(3,2,2),(3,3,1)$. Profiles are numbered from zero by lexicographically sorting the nine row-major $(m,d)$ pairs. [Enumeration](../experiments/apolarity/planes.py) · [Complete profile and certificate inventory](../experiments/apolarity/pair_certificates.json)

## 5. Pair ranks from three-coordinate calculations

Let $P_{ik}=\mathbb C I+Z_{i,2-k}$, with allowed diagonal space $D(P_{ik})\subset\mathbb C^3$ of dimension $1+d$. Denote by $R_A,R_B$ the ranks of the two primal skew maps

$$
 E_{AB}\otimes A\longrightarrow\Lambda^2 A\otimes B,\qquad
 E_{AB}\otimes B\longrightarrow A\otimes\Lambda^2 B.
$$

The kernel of the first consists of tensors in $E_{AB}\otimes A$ symmetric in the two $A$ slots. Under the coordinate pairing, a functional on $S^2A^*\otimes B^*$ gives precisely a symmetric array, with an independent value for each unordered monomial $x_p x_{p'} y_q$. Annihilating $A^* F_{AB}$ requires each slice at the second $A$ index to annihilate $F_{AB}$, so that it belongs to $E_{AB}$. Hence the codimension of the dual multiplication image is exactly the dimension of the skew kernel. Swapping factors proves the second identity. The skew matrices have 144 columns, 324 rows and accept $R_A,R_B\le128$. The dual multiplication matrices have 585 columns, 405 rows and ranks $261+R_A,261+R_B$. Their bound is 389.

Here is a scalar formula that avoids even these matrices. For the first kernel fix the outer $B$ column $k$ and the unordered pair of outer $A$ rows $i,\ell$. When $i<\ell$, the remaining array $X_{hjm}$ is free to be nonsymmetric within this block, since the opposite order of the outer rows is determined by the symmetry. For each $m$, the $h,j$ matrix belongs to $P=P_{ik}$. For each $j$, the $h,m$ matrix belongs to $S=P_{\ell k}$. Write $n_h(P)=\#\{j\ne h:E_{hj}\in P\}$. When $h\ne j,m$, the number of free coordinates is $\sum_h n_h(P)n_h(S)$. Each such coordinate is independent, as off-diagonal matrix units have independent coefficients.

The remaining coordinates split into three disjoint blocks indexed by $t$. In one block write $u_h=X_{hht}$, $v_h=X_{hth}$, sharing $u_t=v_t=X_{ttt}$. Then $u\in D(P)$ and $u_h=0$ for $h\ne t$ with $E_{ht}\notin S$. Define $L(P\mid S,t)$ to be the space of these $u$, $\ell(P\mid S,t)$ its dimension, and $\eta(P\mid S,t)$ the indicator that evaluation $u\mapsto u_t$ has nonzero image. The $v$ space is $L(S\mid P,t)$. Equating $u_t,v_t$ takes one dimension exactly when either evaluation is nonzero. Thus the distinct-outer contribution is

$$
 D(P,S)=\sum_h n_h(P)n_h(S)+
 \sum_t\left(\ell(P\mid S,t)+\ell(S\mid P,t)
 -\max(\eta(P\mid S,t),\eta(S\mid P,t))\right).
$$

When $i=\ell$, the array inside the block is symmetric in $j,m$. Each $h$ allows one variable per unordered pair with repetition of its allowed off-diagonal indices, and $u=v$. Its contribution is

$$
 H(P)=\sum_h {n_h(P)+1\choose2}+\sum_t\ell(P\mid P,t).
$$

For $k=0,1,2$ sum $H(P_{ik})$ over the three $i$ and $D(P_{ik},P_{\ell k})$ over $i<\ell$. The sum over $k$ is $144-R_A$. For $144-R_B$ fix $i$, sum over unordered outer columns $k,\ell$ instead and transpose the local middle matrix ($E_{hj}\leftrightarrow E_{jh}$). The diagonal spaces are unchanged by transposition. All blocks above use independent coordinates and the displayed equations exhaust the slice conditions.

For the actual numbers let $J=\{h\ne t:E_{ht}\notin S\}$ and let $r(J)$ be the rank of coordinate restriction $D(P)\to\mathbb C^J$. Then $\ell=1+d-r(J)$, and $\eta=r(J\cup\{t\})-r(J)$. For $d=0$, $r(J)=1$ on nonempty $J$ and zero otherwise. For $d=2$, $r(J)=|J|$. For $d=1$ the restriction has rows $(1,h_j)$, with $h=(a,b-a,-b)$, and $r(J)=\min(2,\#\{h_j:j\in J\})$. Its complete determinant certificate consists of the unit first entry and the two-row determinants $h_j-h_i$. Their possible vanishing loci on $\mathbb P^1$ are

$$
 b=2a,\qquad a=2b,\qquad a=-b.
$$

They are three distinct points in characteristic zero. All other projective points, including $[1:0]$ and $[0:1]$, give the all-distinct equality pattern. Thus four exact strata suffice for every free family over **all complex parameters**. No numerical root search or general Nullstellensatz oracle is needed. [Three-coordinate implementation and cross-check](../experiments/apolarity/local_counts.py)

Independently, the full skew-matrix pencil gives another elimination certificate for each of the 13 families. Only nine columns depend on $a,b$, one for each extra tensor index. Reduce their two coefficient columns by the echelon basis of the 135 constant columns using the same linear projection. Their nine residual supports are pairwise disjoint, as the extra factor weights are distinct. This is also checked on all 26 matrices. A residual column with rows $a c_i+b d_i$ contributes one to the rank exactly when at least one row is nonzero. A rank-two list of row pairs has no projective common zero. Proportional nonzero pairs specify a single projective zero $[-d_i:c_i]$. An empty residual contributes zero everywhere. The inventory stores every reduced row pair as integers using one common scale for both coefficient columns of each residual. The algorithm sums these contributions with the constant rank. The local formula independently agrees in all 119 discrete cases and all 52 family equality strata. Direct exact elimination on the 405-row dual matrices also agrees in every discrete case and at a generic representative and each rank-changing point of every family. [Pencil computation](../experiments/apolarity/pair_tests.py) · [Full integer residuals](../experiments/apolarity/pair_certificates.json)

All entries below are pairs $(R_A,R_B)$. The point $[1:-1]$ has the generic ranks in each of these profiles. Each row has maximum strictly above 128 in every column.

| Profile | Generic and $[1:-1]$ | $[1:2]$ | $[2:1]$ |
|---:|---:|---:|---:|
| 89 | 123,133 | 123,132 | 121,131 |
| 91 | 124,133 | 124,132 | 123,131 |
| 93 | 125,132 | 124,131 | 123,130 |
| 94 | 127,131 | 127,130 | 126,130 |
| 95 | 130,130 | 129,129 | 129,129 |
| 96 | 128,130 | 127,129 | 126,129 |
| 97 | 128,130 | 127,129 | 127,129 |
| 98 | 131,127 | 130,126 | 130,127 |
| 99 | 130,128 | 129,127 | 129,127 |
| 100 | 133,124 | 131,123 | 132,124 |
| 102 | 130,128 | 129,126 | 129,127 |
| 103 | 133,123 | 131,121 | 132,123 |
| 105 | 132,125 | 130,123 | 131,124 |

## 6. The eight surviving seven-planes

Of the 119 discrete profiles, 39 fail only the first pair test, 39 only the second, and 33 both. The eight rows below are the remaining planes, given by local IDs from §4 at the only potentially nonzero cells. Every unlisted cell is zero. The two nontrivial diagonal lines in each of profiles 30 and 51 already have fixed equal parameters by Borel stability. No point from a positive-dimensional family survives the two tests.

| Survivor | Profile | Cell (0,0) | Cell (0,1) | Cell (1,0) | $R_A,R_B$ |
|---:|---:|---:|---:|---:|---:|
| 0 | 30 | 3 | 3 | 1 | 128,128 |
| 1 | 51 | 5 | 1 | 5 | 128,128 |
| 2 | 109 | 8 | 1 | 1 | 127,127 |
| 3 | 120 | 10 | 0 | 1 | 125,127 |
| 4 | 121 | 10 | 1 | 0 | 128,124 |
| 5 | 129 | 12 | 0 | 1 | 124,128 |
| 6 | 130 | 12 | 1 | 0 | 127,125 |
| 7 | 131 | 13 | 0 | 0 | 125,125 |

The cycle $(p,q,s)\mapsto(q,s,p)$ preserves $M$, permutes $U,V,W$ and their identical upper Borels, and preserves the six degree-three pair tests under relabeling. It takes the ordered pairs $AB,BC,CA$ cyclically to one another. Hence the same list applies to each pair, with independent choices. This uses cyclic relabeling of representations. It does not assume a feasible triple is itself invariant under that relabeling. [Exact survivors](../experiments/apolarity/survivors.json)

## 7. A rank-714 witness for every ordered triple

At a fixed outer $i,k$ a basis of $F_{AB}$ contains the coordinate covector of every absent off-diagonal unit. For $d=0$ it also contains the consecutive diagonal differences $(1,-1,0),(0,1,-1)$. For $d=2$ no diagonal covector remains. For $d=1$, write $h=(x,y,z)$, and use the single diagonal covector $(z-y,x-z,y-x)$, divided by its integer content in these rational cases. The orthogonality equations are $\sum v_i=0$ and $\sum h_iv_i=0$. For the only lines in §6, $[2:1]$ and $[1:2]$, the covector is a signed coordinate difference. This gives 65 independent annihilator columns per plane in all eight cases.

Flatten a triple coordinate to $r=81p+9q+s$. The 729-by-1755 multiplication matrix in degree 111 adjoins a coordinate of the omitted factor to each annihilator basis column in each of the three pairs. Its columns are thus signed unit vectors $e_i$ or signed differences $e_i-e_j$. Make a graph on the 729 coordinates and a ground vertex $729$. A unit gives an edge to ground and a difference gives an undirected edge $i,j$. The matrix is an oriented graph incidence matrix with the ground row removed. Its rank is $729-c$, where $c$ is the number of components avoiding ground. For a direct proof, the transpose kernel consists exactly of coordinate arrays constant on every component and zero on the component of ground. Equivalently, a tree supplies independent signed incidence columns by deleting a leaf recursively. Its square minor after deleting the root row has determinant $\pm1$.

In **each slot** intersect the edge sets of its eight candidates, then take the union of these three intersections. Every resulting edge is an available column for every actual triple. There are 531 common edges per slot and 1,035 distinct edges in their union. First mark the 657 coordinates already adjacent to ground. Direct equality edges add 24 new coordinates in one synchronous pass, three in the next and zero in the next. Each marked coordinate vector is in the common span, by induction on these two propagation passes. Of the 45 remaining coordinates, the 27 zero-weight ones are exactly $r$ corresponding to $a_{ij}b_{jk}c_{ki}$. They form a connected component with 42 common edges. A specified tree of 26 of them gives 26 independent differences in this component, disjoint from the 684 coordinate vectors just obtained. The remaining 18 coordinates are isolated in this common graph. Hence its rank is exactly $684+26=710$.

The 19 ungrounded components each occupy a different torus weight. In dual coordinates the weight at $((i,j),(h,k),(m,n))$ is $(e_n-e_i,e_j-e_h,e_k-e_m)$ for $U,V,W$. It vanishes exactly on the 27 cycle coordinates and distinguishes the 18 remaining isolated rows. After the 710 common dimensions are removed **every residual weight block has dimension one**.

Only the first slot $AB$ is needed for the rest. The following four isolated coordinates in each row become grounded using columns of that first slot together with the common span. Each is a unit column or is joined to a previously grounded coordinate by a difference column. Four distinct isolated coordinates add four independent vectors. The six choices in the last row share all four witnesses.

| First-slot survivor | Four additional coordinate rows |
|---|---|
| 0 | 128, 209, 212, 452 |
| 1 | 91, 92, 100, 101 |
| 2, 3, 4, 5, 6, 7 | 91, 92, 452, 455 |

This proves $\operatorname{rank}\mu_{111}\ge714>713$ for all triples without any per-triple certificate. The three four-element witness sets suffice, and no four-element set can serve two of the first three survivors in this construction, since their available sets have pairwise intersections of size at most two. Four is the least number of independent vectors needed on top of this 710-dimensional common subspace.

The compact binary is hex **ffef53336100643108821820c008a4aa**. Six little-endian bytes select 26 of the 42 lexicographically sorted zero-weight edges. The next eight little-endian bytes encode twelve five-bit, zero-based indices into the 18 sorted isolated row IDs, group by group and least significant index first. The final two bytes contain eight two-bit group selectors. Verification regenerates common edges, propagates zero coordinates, traverses the selected cycle tree, and checks membership of each of the four first-slot vectors. No determinant oracle or access to the Sage return lists is required. [16-byte certificate](../experiments/apolarity/compact_certificate.bin) · [Verifier](../experiments/apolarity/compact_witness.py)

As a second computation, exact integer elimination of the original 729-by-1755 matrix was run on **all 512 ordered triples**. It agreed in every instance with the quotient graph computation. For the cyclic order-three action, the eight constant triples have orbit size one and every other orbit has size three, giving $(512+2\cdot 8)/3=176$ orbits. The histogram counts below use no transpositions. [Full graph certificate table](../experiments/apolarity/triple_certificates.json) · [Direct matrix recomputation](../experiments/apolarity/triple_tests.py)

| Rank | 718 | 719 | 720 | 721 | 722 | 723 | 724 | 725 | 726 | 727 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Ordered triples | 1 | 18 | 50 | 102 | 60 | 168 | 43 | 57 | 12 | 1 |
| Cyclic orbits | 1 | 6 | 18 | 34 | 20 | 56 | 17 | 19 | 4 | 1 |

Together §§1–7 give the contradiction to $\text{HasBorderRankLE}(16)$ for the exact pinned coordinate convention.

## 8. Source discrepancies and verification boundary

Section 6 of the paper prints $7=16-4$ for the complement. The correct count is $16-9=7$. That section also prints $144\times405$ for the pair-test matrices. The implemented dual maps have dimensions $405\times585$ and the primal skew maps have dimensions $324\times144$. The paper's eight surviving actual planes, 512 triples, 176 cyclic representatives and final failure of every triple agree with the independent calculation. [Paper, §6](https://arxiv.org/html/1911.07981#S6)

At lines 51–52 in the downloaded generic Sage implementation, a successful 111 matrix is appended to the 110 list, and the returned 111 list is never populated. A literal zero length for that latter list would therefore carry no information. The success branch would need to append to the 111 list. The exact ranks above make its branch condition false in every instance. At lines 200–203 the incoming-edge inequality computes a cokernel dimension and then uses a stale kernel dimension. For this particular module, every one of the 206 incoming edge subsets of size at least two has cokernel dimension zero, directly checked from the 54 published matrices. Substituting a nonnegative stale value for zero can only weaken those constraints. The direct commutator enumeration in §4 does not use either implementation shortcut. The optional source comparison checks the two published snapshots by SHA-256 and compares every numeric input with the archived table. [Published Sage implementation](https://people.tamu.edu/~jml/borderapolarity.sage) · [Literal-input and cokernel checks](../experiments/apolarity/source_check.py)

The standalone Python checks use integer and rational arithmetic. The submitted Lean file proves the root directly from the pinned definitions of the tensor, rank and closure. Its joint-space argument bounds the annihilator by 15 dimensions, equivalently giving image rank at least $729-15=714$. The separate exact-type driver and transitive axiom check establish the proof’s logical dependencies. [Finite verification](../experiments/apolarity/verify.py) · [Tensor-to-graph bridge](../proof/modules/BRJoin.lean) · [Lean audit](LEAN_AUDIT.md)
