# Arithmetic Tensor Geometry Done Right

* [Arithmetic Tensor Geometry DoneR ight](https://perelmanai.github.io/atg/book.pdf) - @perelman020306

# vs *Arithmetic Tensor Geometry Done Right*

## Metadata and Maintenance Protocol

* **Stable Identifier Scheme:** `ATG-CH<nn>-<kind><num>` where `<kind>` is `D` (Definition), `C` (Construction), `L` (Lemma), `T` (Theorem), `CR` (Cited Result), `CE` (Counterexample), or `P` (Problem/Example).

---

## Chapter 0 — Why arithmetic has a geometry

| ID & Section / theorem | Mathematical statement | Assumptions | Agda Counterpart | Coverage | Differences | Remaining work | Applications |
|---|---|---|---|---|---|---|---|
| `ATG-CH00-P0.2` Ch. 0 (pp. 7–8), Prob. 0.2 | Weighted corner cuts on any triangle: $cx + ay + bz \ge \frac{a+b+c}{2}n$ for pairwise wire capacities $x,y,z \ge 0$ meeting $x+z \ge n$, $x+y \ge n$, $y+z \ge n$. | Triangle inequality in $\mathbb{R}^2$; nonnegative wire capacities. | None. | Missing | — | Formalize triangle-inequality tangent-weight LP duality in $\mathbb{Q}$. | Network coding, QEC cut bounds. |
| `ATG-CH00-CE0.1` Ch. 0 (pp. 8–9) | Superposition trap: $U$ (sum of three pairwise wires) and $Y = D_{ABC}(d)$ share identical cut ranks $d$ across every cut. | $d \ge 2$, field. | None directly. | Missing | — | Formalize 3-way diagonal vs. little Coppersmith–Winograd tensor cut-rank equality. | Separates cut rank from asymptotic spectrum. |
| `ATG-CH00-CE0.2` Ch. 0 (p. 11), Prob. 0.1 | $2 \times 2$ rank-1 impostor $Z = \begin{pmatrix} 1 & M^{-1} \\ M & 1 \end{pmatrix}$ with $M = 2^q$ gives $I_2 = Z + G + L$, $G \in 2^q\mathbb{Z}$, $L$ tiny, but forces denominator exponent $b \ge q$. | Dyadic rationals $2^{-b}\mathbb{Z}$, $q \ge 1$. | None. | Missing | — | Formalize dyadic two-error decomposition and rank-1 counterexample. | Illustrates denominator ratio $b/(b+q)$ barrier. |
| `ATG-CH00-P0.4` Ch. 0 (pp. 10, 13), Prob. 0.4 | Scalar conjugate rigidity in $\mathbb{Z}[\sqrt{2}]$: $x^+ + x^- = 2a$ forbids $\|x^+ - 1\| < 1/4$ and $\ |x^- - v\| < 1/4$ for even $v$. | $a, b \in \mathbb{Z}$, $v$ even. | None. | Missing | — | Formalize $\mathbb{Z}[\sqrt{2}]$ norm/trace basics. | Prototype of Ch. 11 field-trace transfer. |

---

## Chapter 1 — Tensors and local maps

| ID & Section / theorem | Mathematical statement | Assumptions | Agda Counterpart | Coverage | Differences | Remaining work | Applications |
|---|---|---|---|---|---|---|---|
| `ATG-CH01-D1.1` Def. 1.1 (p. 14) | Tensor in coordinates $T \in U \otimes V \otimes W$; simple tensor $(u \otimes v \otimes w)_{ijk} = u_i v_j w_k$. | Finite-dimensional vector spaces over a field, chosen bases. | [`Tensor.RankOne`](../src/Tensor/RankOne.agda). | Partial | Agda provides coordinate-exchange criterion for rank one over a field with finite pivot search (computational content), rather than a general multi-site tensor API. | Generalize to arbitrary finite site sets $S$ and multilinear dual evaluation. | Tensor decomposition, ZK/PQC multilinear schemes. |
| `ATG-CH01-D1.2` Def. 1.2 (p. 15) | Tensor restriction $X \le Y$ iff $X = (A \otimes B \otimes C)Y$ for local linear maps $A,B,C$. | Finite list of sites, field. | [`Arithmetic.DiagonalRestriction`](../src/Arithmetic/DiagonalRestriction.agda), [`Arithmetic.DiagonalTensor`](../src/Arithmetic/DiagonalTensor.agda) ([`Tensor.Restriction.Restricts`](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/Tensor/Restriction.agda)). | Unverified correspondence | Agda proves restriction criteria specifically for **diagonal tensors** (order $\ge 2$, sufficiency at order 1) with copy-cost form `as ⊴[r] S`, and `Arithmetic.TensorInterpolation` (`act-iso`, `act-iso′`) for invertible local maps on tables over $[d]^n$. | Audit existing Tensor.Restriction. | Asymptotic spectrum, algebraic complexity. |
| `ATG-CH01-T1.3` Thm. 1.3 (p. 17) | A dimension-$d$ wire on each edge of a finite connected graph restricts to $D_V(d)$. | Connected graph, $\| V\ | \ge 2$, $d \ge 1$. | `Arithmetic.ConnectedSelector` (`along`, `constant`, `recover`). | Partial | Agda proves that an edge-consistent selector assignment on a connected graph is constant—the combinatorial core of the theorem—without packaging the full tensor restriction map. | Add the tensor-level restriction map and wire-contraction wrapper. | Distributed secret sharing, QEC/ZK selector consistency. |
| `ATG-CH01-C1.1` Ch. 1 (p. 16) | Kronecker product $(X \otimes Y)_{(i,j),(k,l)} = X_{ik} Y_{jl}$ and shared labels $D_I(d)$. | Finite index sets, field/ring. | [`Matrix.KroneckerRing`](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/Matrix/KroneckerRing.agda) (`⊗-+ˡ`, `⊗-+ʳ`, `⊗-negˡ`, `⊗-negʳ`, `⊗-0ˡ`, `⊗-0ʳ`); [`Relation.Multiplicity`](../src/Relation/Multiplicity.agda) (parallel multiplicity as Kronecker product). | Partial | Agda proves ring/bilinearity laws for Kronecker products over commutative rings (more general scalars) and multiplicity semantics, without defining $D_I(d)$ directly as a tensor resource. | Define $D_I(d)$ and prove $D_I(d_1) \otimes D_I(d_2) \cong D_I(d_1 d_2)$ (Prob. 1.2). | Wire networks, QEC/ZK parallel composition. |

---

## Chapter 2 — Flattenings and cut rank

| ID & Section / theorem | Mathematical statement | Assumptions | Agda Counterpart | Coverage | Differences | Remaining work | Applications |
|---|---|---|---|---|---|---|---|
| `ATG-CH02-D2.1` Def. 2.1 (p. 19) | Flattening $T_A$ across cut $A \mid A^c$ and cut rank $r_A(T) = \operatorname{rank} T_A$. | Finite site set $S$, field. | [`Relation.Difunctional`](https://github.com/verify-right/agda-module-theory/blob/develop/src/Relation/Difunctional.agda), [`Tensor.RelationRank`](../src/Tensor/RelationRank.agda); [`Group.SubgroupRank`](../src/Group/SubgroupRank.agda). | Unverified correspondence | Agda computes flattening rank for difunctional relations (= number of classes) and subgroup indicators ($n = \|X\|\|Y\|/\|C\|$ over every field), not arbitrary multi-site tensors. | Audit existing Tensor.CutRank. | Entanglement / cut rank in QEC, communication complexity. |
| `ATG-CH02-T2.2` Thm. 2.2 (p. 19) | If $X \le Y$, then $r_A(X) \le r_A(Y)$ for every cut $A \mid A^c$. | Field. | [`LinearAlgebra.KroneckerRank`](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/LinearAlgebra/KroneckerRank.agda) (`kronecker-rank`, `rank-productˡ`, in `agda-linear-algebra`). | Unverified correspondence | Agda proves $\operatorname{rank}(A \otimes B) = \operatorname{rank}(A)\operatorname{rank}(B)$ and $\operatorname{rank}(XY) \le \operatorname{rank}(Y)$ over $\mathbb{F}_q$ (which gives the core of both Thm. 2.2 and multiplicativity of cut rank), but not over $\mathbb{C}$ or packaged for $T_A$. | Audit existing restriction monotonicity. | Monotone tensor invariants. |
| `ATG-CH02-T2.3` Thm. 2.3 (p. 20) | Crossing-label formula: $\log r_A\left(\bigotimes_\nu D_{I_\nu}(d_\nu)\right) = \sum_{\nu: I_\nu \cap A \ne \emptyset, I_\nu \cap A^c \ne \emptyset} \log d_\nu$. | Finite product of shared labels. | None. | Missing | — | Formalize disjoint identity-block structure of flattenings of label products. | Block averaging in Ch. 8. |
| `ATG-CH02-CE2.1` Ch. 2 (p. 21) | Little Coppersmith–Winograd $U$ and $Y = D_{ABC}(d)$ have identical cut rank $d$ at every cut. | $d \ge 2$, field. | None. | Missing | — | Formalize row-support linear independence argument. | Counterexample motivating Ch. 4–6. |

---

## Chapter 3 — Constructing tensors

| ID & Section / theorem | Mathematical statement | Assumptions | Agda Counterpart | Coverage | Differences | Remaining work | Applications |
|---|---|---|---|---|---|---|---|
| `ATG-CH03-T3.1` Thm. 3.1 (p. 24) | Ordinary addition of two bits requires $D_{ABC}(3)$ over $\mathbb{R}$ and $D_{ABC}(4)$ with nonnegative maps. | $\mathbb{R}$ (or nonnegative reals). | None. | Missing | — | Formalize Karatsuba 3-term decomposition and nonnegative box-support argument. | Bilinear complexity, arithmetic circuits. |
| `ATG-CH03-T3.2` Thm. 3.2 (p. 25) | Addition tensor $\sum_{i=0}^{m-1}\sum_{j=0}^{n-1} e_i \otimes e_j \otimes e_{i+j}$ requires shared label size exactly $m+n-1$ over $\mathbb{R}$ or $\mathbb{C}$. | Infinite field ($\mathbb{R}$ or $\mathbb{C}$); $m,n \ge 1$. | [`Arithmetic.VandermondeInverse`](../src/Arithmetic/VandermondeInverse.agda) (`VN`, `NV`, `grid-iso`); [`Arithmetic.HermiteMatrix`](../src/Arithmetic/HermiteMatrix.agda) (`JN`, `NJ`, `grid-iso`). | Alternative approach | Agda proves explicit two-sided inverses for Vandermonde and Hermite jet matrices over **any commutative ring** with unit-separated nodes (algebraically stronger than $\mathbb{R}, \mathbb{C}$), with constructive inverse $N$, but does not package Lagrange interpolation as a tensor restriction of $D_{ABC}(m+n-1)$. | Wrap `VandermondeInverse` into an explicit `Restricts` proof for the addition tensor. | Fast polynomial multiplication, PQC/ZK (NTT/sumcheck/FRI). |
| `ATG-CH03-C3.1` Ch. 3 (pp. 25–26) | Parity test tensor via local indicator $e_i \otimes e_j \otimes e_k \mapsto 1_{\{k = i \oplus j\}}$. | Wire $BD$ of size 2. | [`Arithmetic.EqualitySelector`](../src/Arithmetic/EqualitySelector.agda) (`extraction`, `filter-powers`, `quadratic-match`, `quadratic-mismatch`); [`Arithmetic.WireRewrite`](https://github.com/verify-right/agda-fermions/blob/develop/src/Arithmetic/WireRewrite.agda). | Alternative approach | Agda formalizes polynomial/ring-level equality selection and rewrite certificates (`Rewrite`, `substitute`) rather than Boolean parity-gate tensors. | Add parity-check tensor construction over $\mathbb{F}_2$. | QEC syndrome checks, ZK equality proofs. |

---

## Chapter 4 — Mean width and perimeter

| ID & Section / theorem | Mathematical statement | Assumptions | Agda Counterpart | Coverage | Differences | Remaining work | Applications |
|---|---|---|---|---|---|---|---|
| `ATG-CH04-D4.1` Def. 4.1 (p. 28) | Normalized mean width $\Delta(I) = \frac{1}{2}\int_0^\pi b_I(\theta)\,d\theta$. | Nonempty finite $I \subset \mathbb{R}^2$. | None. | Missing | No real analysis/measure theory library in `THEOREM-INDEX.md`. | Formalize rational/piecewise-linear perimeter or add real-analysis layer. | Geometric tensor functionals. |
| `ATG-CH04-T4.2` Thm. 4.2 (p. 29) | $\Delta(I) = \frac{1}{2}\operatorname{perimeter}(\operatorname{conv} I)$. | Nondegenerate polygon in $\mathbb{R}^2$. | None. | Missing | — | Same as above. | Planar cost calculation. |
| `ATG-CH04-T4.3` Thm. 4.3 (p. 30) | Integrated cut rank $J(Y) = w(Y) = \sum_\nu \Delta(I_\nu) \log d_\nu$. | Product of shared labels. | None. | Missing | — | Same as above. | Exact cost of label products. |
| `ATG-CH04-D4.4` Def. 4.4 & CE (pp. 30–31) | Direct sum $U \oplus V$; counterexample $J(U \oplus V) = 2\log(d+1)$ vs. $J(U)=J(V)=\log d$. | Collinear sites $0,1,2$. | None. | Missing | — | Formalize direct-sum block-diagonal cut rank additivity. | Motivates spectral points (Ch. 5). |

---

## Chapter 5 — The asymptotic spectrum of tensors

| ID & Section / theorem | Mathematical statement | Assumptions | Agda Counterpart | Coverage | Differences | Remaining work | Applications |
|---|---|---|---|---|---|---|---|
| `ATG-CH05-D5.1` Def. 5.1 (p. 33) | Spectral point $\phi$: $\phi(0)=0$, $\phi(1)=1$, additive on $\oplus$, multiplicative on $\otimes$, monotone under $\le$. | Field, $\| S\ | \ge 2$. | None. | Missing | — | Define spectral-point record over a field / semiring. | Asymptotic tensor complexity. |
| `ATG-CH05-T5.2` Thm. 5.2 (p. 34) | $H(\sum_{i=1}^m T_i) \le \max_i H(T_i) + a \log m$ for $H = a \log \phi$. | $a > 0$, identical formats. | None. | Missing | — | Formalize smooth-max / log-sum-exp bound (requires $\mathbb{R}$ or rational upper bounds). | Overhead of summing alternatives. |
| `ATG-CH05-D5.3` Def. 5.3 (p. 34) | Asymptotic restriction $X \lesssim Y$ ($X^{\otimes n} \le \bigoplus_{i=1}^{m_n} Y^{\otimes n}$ with $\log m_n = o(n)$). | Finite site set $S$. | None. | Unverified correspondence | — | Audit Codex's asymptotic preorder development. | Asymptotic complexity. |
| `ATG-CH05-CR5.4` Cited 5.4 (p. 35) | Strassen's strict spectral comparison: $\forall \phi.\,\phi(X) < \phi(Y) \implies \exists C.\, X^{\otimes n} \le \bigoplus_{i=1}^C Y^{\otimes n}$. | $X, Y \ne 0$. | None. | Missing | Relies on classical separating-hyperplane theorem (non-constructive in general). | Either postulate classically (breaks `--safe` constructive discipline) or prove a finite/constructive proxy. | Core of Part I. |
| `ATG-CH05-T5.5` Thm. 5.5 (p. 36) | Polynomial interpolation of tensor powers: $F(t) = t^s X + \dots + t^d X_d \le Y$ ($\forall t \ne 0$) $\implies X \lesssim Y$. | Infinite field. | [`Arithmetic.VandermondeInverse`](../src/Arithmetic/VandermondeInverse.agda), [`Arithmetic.HermiteMatrix`](../src/Arithmetic/HermiteMatrix.agda). | Unverified correspondence | Agda has the exact constructive univariate interpolation/inverse engine (`VN`, `NV`), but not the asymptotic tensor-power wrapper $F(t)^{\otimes n}$. | Audit checked polynomial degeneration and tensor-power certificates. | Degeneration / border rank. |

---

## Chapter 6 — Moving and copying labels

| ID & Section / theorem | Mathematical statement | Assumptions | Agda Counterpart | Coverage | Differences | Remaining work | Applications |
|---|---|---|---|---|---|---|---|
| `ATG-CH06-CR6.1` Cited 6.1 (p. 38) | Existence of compatible planar measurements $H(T) = \Delta(S)\log \phi_S(T)$, jointly convex (`[EG]`, Thm. 1.1). | Complex tensors, finite planar placements. | None. | Missing | Heavy non-constructive / metric-geometry (`CAT(0)`) existence theorem. | Keep as external axiom/interface if formalized. | Foundation of Ch. 6–17. |
| `ATG-CH06-T6.2` Thm. 6.2 (p. 39) | Transport inequality: $\|H(T;x) - H(T;y)\| \le \sum_i \ |x_i - y_i\| \log d_i$. | $T \ne 0$, compatible $H$. | None. | Missing | — | Straightforward once `CompatibleSystem` interface is defined. | Grid discretization. |
| `ATG-CH06-T6.3` Thm. 6.3 (p. 40) | Copying a readable label: $H(T^+) - H(T) \le [\delta(A \cup B) - \delta(A)] \log q$; submodularity of $\delta$. | $T \ne 0$, $A \ne \emptyset$. | [`Lattice.Submodular`](https://github.com/verify-right/agda-module-theory/blob/develop/src/Lattice/Submodular.agda), [`Optimize.Extremal`](../src/Optimize/Extremal.agda) (abstract gap submodularity defect). | Alternative approach | Agda formalizes **abstract lattice submodularity** and extremals constructively (not geometric $\delta(I)$ on planar sets). | Instantiate `Submodular` once $\delta(I)$ is available. | Submodularity, HN theory. |
| `ATG-CH06-T6.4` Thm. 6.4 (p. 44) | Entropy of readable label: $H(T) \ge \Delta(A) h(p) + \sum_j p_j H(T_j)$. | $A \ne \emptyset$, nonzero blocks $T_j$. | [`LinearAlgebra.ConditionalInformation`](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/LinearAlgebra/ConditionalInformation.agda) (`observation-count`); [`Lattice.NormalisedTable`](../src/Lattice/NormalisedTable.agda). | Partial | Agda formalizes finite-field counting entropy $q^{\operatorname{rank} B} \|\operatorname{im}(A K_B)\| = q^{\operatorname{rank}[A;B]}$ and normalised $\mathbb{Q}$-tables, not real Shannon entropy $h(p)$ on tensors. | Add multinomial-coefficient bounds (no Stirling needed, matching book p. 43). | Information theory, ZK hiding (`ZK.PerfectHiding`). |

---

## Chapter 7 — Choosing a placement

| ID & Section / theorem | Mathematical statement | Assumptions | Agda Counterpart | Coverage | Differences | Remaining work | Applications |
|---|---|---|---|---|---|---|---|
| `ATG-CH07-T7.1` Thm. 7.1 (p. 47) | Positive $x,y,z$ summing to $2$ are planar triangle side lengths iff $x,y,z \le 1$. | $x,y,z > 0$, $x+y+z=2$. | None. | Missing | — | Elementary check over $\mathbb{Q}$ / $\mathbb{R}$. | Optimal placement verification. |
| `ATG-CH07-C7.1` Ch. 7 (pp. 46–48) | Optimal triangle placement ($x=2/5, y=z=4/5 \implies d \le 243$), flat triangle boundary ($a \ge 2$), and detour gain $g(C) = \sqrt{1+h^2}-1$. | Planar triangle, normalized $\Delta = 1$. | None. | Missing | — | Formalize rational LP bounds over feasible side lengths. | Ch. 14 Leopoldt inspector geometry. |

---

## Chapter 8 — Norm and divisibility errors

| ID & Section / theorem | Mathematical statement | Assumptions | Agda Counterpart | Coverage | Differences | Remaining work | Applications |
|---|---|---|---|---|---|---|---|
| `ATG-CH08-D8.1` Def. 8.1 (p. 50) | Two-error decomposition $Y = Z + G + L$ with $Z_i \in 2^{-b}\mathbb{Z}$, $G_i \in 2^q\mathbb{Z}$, $\|L\| _F \le \epsilon \ |Y\|_F$. | $b \ge 0$, $q \ge 1$, $\epsilon \ge 0$. | None. | Missing | — | Define dyadic two-error record over $\mathbb{Z} \times \mathbb{N}$ (exact rational $\|L\|_F^2 \le \epsilon^2 \|Y\|_F^2$). | Part II foundation. |
| `ATG-CH08-L8.1` Ch. 8 (p. 52) | Hadamard's inequality $\|\det C\| \le \prod_i \ |r_i\|$ and AM–GM bound $\|\det C\| \le (\|C\|_F / \sqrt{s})^s$. | $C \in \mathbb{C}^{s \times s}$ (or $\mathbb{Z}^{s \times s}$). | `Matrix.IntegerHadamard` (`hadamard-ℤ`), `Arithmetic.SmithHadamard` (`index-bound`, `prime-bound`); `Algebra.AMGM` (`amgm`). | Specialization | Agda proves **exact, constructive integer** Hadamard and AM–GM ($r^r \prod x \le (\sum x)^r$ over $\mathbb{N}$), without square roots or $\mathbb{C}$. | Generalize to $\mathbb{Q}$ / $\mathbb{Q}(i)$ if needed for complex Frobenius errors. | Determinant/lattice bounds in PQC (LWE/NTRU). |
| `ATG-CH08-T8.2` Thm. 8.2 (p. 53) | Rank retained across a cut: $R \ge (1-\epsilon^2) r \frac{q - \log(1 + \epsilon/\sqrt{1-\epsilon^2})}{q+b}$. | $Y$ product of shared labels, $\epsilon < 1$. | [`Arithmetic.SmithMinor`](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/Arithmetic/SmithMinor.agda), [`Arithmetic.RationalRank`](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/Arithmetic/RationalRank.agda), [`Arithmetic.DeterminantValuation`](https://github.com/verify-right/agda-module-theory/blob/develop/src/Arithmetic/DeterminantValuation.agda), [`Arithmetic.PrimeBudget`](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/Arithmetic/PrimeBudget.agda), [`Arithmetic.SmithPrimeBudget`](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/Arithmetic/SmithPrimeBudget.agda). | Partial | Agda has the exact **divisibility/minor side** (`det A = ±∏ d_i`, `v_p(det A) ≤ Σ δ_j`, nonzero minor at pivot count), `SmithHadamard`, and `AMGM`, but lacks the Frobenius/norm error perturbation $L = I_r - B$ and the $\log_2$ inequality. | Combine `SmithMinor` + `hadamard-ℤ` + Frobenius kernel bound $s \ge (1-\epsilon^2)r$. | Robust rank bounds, arithmetic rigidity. |

---

## Chapter 9 — The two-error theorem

| ID & Section / theorem | Mathematical statement | Assumptions | Agda Counterpart | Coverage | Differences | Remaining work | Applications |
|---|---|---|---|---|---|---|---|
| `ATG-CH09-D9.1` Def. 9.1 (p. 55) | Planar supremum $P(T) = \sup_H H(T)$ over all compatible ordinary planar systems. | Complex tensors. | None. | Missing | — | Depends on `ATG-CH06-CR6.1`. | Uniform upper bounds. |
| `ATG-CH09-CR9.2` Cited 9.2 (p. 56) | Planar two-error bound (`[AT]`, Thm. 1.1): $\theta w(Y) - P(Z) \le (\alpha + \beta)\operatorname{diam}(S)\log N_Y + \Delta(S)\log 3$. | $\theta = 1 - \alpha - \beta > 0$. | None. | Missing | Major cited theorem of `[AT]`. | Requires Ch. 10 modular comparison engine. | Part III applications. |
| `ATG-CH09-T9.3` Thm. 9.3 (p. 57) | Asymptotic wire bound: $\liminf_{n\to\infty} c_n / n \ge w(Y)$ when $\epsilon_n \to 0$, $b_n/q_n \to 0$, $m_n = 2^{o(n)}$. | Follows from Cited 9.2. | None. | Missing | — | Direct corollary once `ATG-CH09-CR9.2` is postulated or proved. | Wire capacity lower bounds. |

---

## Chapter 10 — Modular comparison

| ID & Section / theorem | Mathematical statement | Assumptions | Agda Counterpart | Coverage | Differences | Remaining work | Applications |
|---|---|---|---|---|---|---|---|
| `ATG-CH10-D10.1` Def. 10.1 (p. 60) | Modular comparison $X \le_M Y$ with dyadic entries, $2^{\delta n}$ copies, $2^{cn}\mathbb{Z}$ and $2^{-cn}$ errors. | Dyadic tensors, $\forall \delta>0, c \ge 1$. | None. | Missing | — | Define dyadic modular comparison predicate. | Transitive error calculus. |
| `ATG-CH10-L10.1` Ch. 10 (p. 61) | Norm discard threshold $\alpha = \log(1+3\epsilon)$ and divisibility discard threshold $\beta = b/(b+q)$. | $l > \alpha$, $u > \beta$, $l+u < 1$. | None. | Missing | — | Elementary binomial sum over $\mathbb{Q}$ / $\mathbb{N}$ (clearing denominators). | Tensor-power concentration. |
| `ATG-CH10-C10.1` Ch. 10 (pp. 61–63) | Check/copy grid boundary sweep and random signed permutation Gram identity $\mathbb{E}(VQ)^*VQ = \frac{\|V\| _F^2}{D}I$. | Finite $D$, uniform signed permutations. | None. | Missing | — | Formalize finite expectation over signed permutations (compatible with `agda-probability`). | Norm propagation without blowup. |
| `ATG-CH10-CR10.2` Cited 10.2 (p. 64) | Refined two-error bound (`[AT]`, Thm. 8.1): $\theta(w - P(Z)) \le \alpha K_L + \beta K_G + \Delta(S) h(\theta,\alpha,\beta)$. | $\theta > 0$, modular spectral plane. | None. | Missing | Cited theorem of `[AT]`. | Deep metric-geometry / routing induction (`[AT]` §§9–15). | Sharp arithmetic rigidity. |

---

## Chapter 11 — Field traces and arithmetic transfer

| ID & Section / theorem | Mathematical statement | Assumptions | Agda Counterpart | Coverage | Differences | Remaining work | Applications |
|---|---|---|---|---|---|---|---|
| `ATG-CH11-D11.1` Def. 11.1 (p. 66) | Field trace $\operatorname{Tr}_{K/\mathbb{Q}}(u) = \sum_{\sigma: K \hookrightarrow \mathbb{C}} \sigma(u)$. | Number field $K$, $[K:\mathbb{Q}] = r$. | [`LinearAlgebra.TwistedTrace`](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/LinearAlgebra/TwistedTrace.agda) (`trace-fixed`, `θ-tr`, `tr-end`); [`LinearAlgebra.FrobeniusDescent`](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/LinearAlgebra/FrobeniusDescent.agda), [`LinearAlgebra.FrobeniusDescentExact`](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/LinearAlgebra/FrobeniusDescentExact.agda). | Alternative approach | Agda formalizes **periodic-automorphism twisted trace** ($\theta^f = \mathrm{id}$, no division by $f$) and Frobenius trace-dual descent over $\mathbb{F}_q$ constructively, rather than $\mathbb{C}$-embeddings of number fields. | Add finite-extension trace $\operatorname{Tr}_{K/\mathbb{Q}}$ over $\mathbb{Q}(\sqrt{d})$ / cyclotomic fields. | Galois descent, PQC (NTRU/RLWE), ZK (Galois automorphisms). |
| `ATG-CH11-T11.2` Thm. 11.2 (p. 67) | Quadratic transfer in $\mathbb{Q}(\sqrt{2})$: $\|T_n^+ - Y_n\| _F, \ |T_n^- - V_n\|_F = o(\|Y_n\|_F) \implies \liminf P(V_n)/n \ge w(Y)$. | $A_n, B_n, V_n$ integral. | None. | Missing | — | Straightforward algebra from `ATG-CH09-CR9.2`. | Transferring rank bounds across conjugates. |
| `ATG-CH11-D11.3` Def. 11.3 (p. 68) | Uniform polynomial certificate $\Phi(z) = V$ with uniform $P(\Phi(z')) \le u$. | Polynomial $\Phi$ with $\mathbb{Z}$-coefficients. | None. | Missing | — | Formalize degree/denominator bounds for rounded polynomial evaluations. | Precision–denominator balancing. |

---

## Chapter 12 — Arithmetic bounds on slice rank

| ID & Section / theorem | Mathematical statement | Assumptions | Agda Counterpart | Coverage | Differences | Remaining work | Applications |
|---|---|---|---|---|---|---|---|
| `ATG-CH12-D12.1` Def. 12.1 (p. 71) | Slice rank $\operatorname{sr}(Z)$ over $\mathbb{C}$: minimum number of slices $u_i M_{jk}, v_j N_{ik}, w_k R_{ij}$ summing to $Z$. | 3-order tensor over $\mathbb{C}$. | None. | Missing | — | Define slice rank over any commutative ring/field. | Additive combinatorics (cap set), algebraic complexity. |
| `ATG-CH12-T12.2` Thm. 12.2 (p. 72) | For $Y = D_{ABC}(d) = Z + G + L$ with $t < 1$, $\operatorname{sr}(Z) \ge \frac{1}{27} d^{1/2 - 9t/2}$. | Follows from `ATG-CH09-CR9.2` + two-wire orientation packing. | None. | Missing | — | Formalize orientation-grouped two-wire packing upper bound (elementary). | Robust slice-rank lower bounds. |

---

## Chapter 13 — Heights and adelic comparison

| ID & Section / theorem | Mathematical statement | Assumptions | Agda Counterpart | Coverage | Differences | Remaining work | Applications |
|---|---|---|---|---|---|---|---|
| `ATG-CH13-D13.1` Def. 13.1 (p. 76) | $p$-adic absolute value $\|x\| _p = p^{-v_p(x)}$ and ultrametric inequality. | Prime $p$, $x \in \mathbb{Q}$. | `Algebra.UltrametricPartition`, `Algebra.RationalUltrametric` (`equivalence`, `nested`); `NumberTheory.Valuation`. | Partial | Agda formalizes general $\mathbb{N}$- and $\mathbb{Q}$-valued ultrametrics and $p$-adic valuations (`SmithValuation`), without real-valued $p^{-v_p(x)}$. | Connect `NumberTheory.Valuation` to `RationalUltrametric` for $\mathbb{Q}_p$-style norms. | $p$-adic geometry, arithmetic coding. |
| `ATG-CH13-T13.2` Thm. 13.2 (p. 76) | Product formula over $\mathbb{Q}$: $\log\|x\| _\infty + \sum_p \log\ |x\|_p = 0$. | $x \in \mathbb{Q}^\times$. | `Arithmetic.SmithPivotValuation` (`valuation-prod`, `index-prod`). | Partial | Agda proves the exact **cleared-denominator multiplicative form** for Smith pivot valuations over finite lists of distinct primes (no logarithms or $\mathbb{R}$). | Add explicit rational product formula $\prod_p p^{v_p(x)} = \|x\|_\infty$. | Adelic comparison. |
| `ATG-CH13-T13.3` Thm. 13.3 (p. 78) | Adelic comparison for integer matrices: $\sum_p \log \frac{q}{\sum_{j=1}^q \|d_j\| _p^\lambda} \le \lambda \log \ |T\|_F$. | Nonzero integer matrix $T$ of rank $q > 0$, $\lambda > 0$. | `Algebra.LocalMean`, `Arithmetic.AdelicComparison` (`local-mean`, `Local.comparison`, `Smith.adelic-comparison`), `Arithmetic.SmithPivotValuation.Comparison.adelic-comparison`. | **Constructively stronger** (at integer scale $\ell$) / Specialization (no real $\lambda, \log$) | **Direct headline match.** `THEOREM-INDEX.md` explicitly cites "ATG book Theorem 13.3 at integer scale $\ell$ over a finite list of distinct primes, with denominators cleared and both sides raised to the power $2q$." Unconditional via `SmithPivotValuation` (`e_{p,j} = v_p(d_j)`). Constructively avoids real logarithms and non-integer $\lambda$. | Extend from integer scale $\ell$ to rational $\lambda = a/b$ (requires rational-power inequalities). | Simultaneous $p$-adic + archimedean matrix bounds. |
| `ATG-CH13-CR13.4` Cited 13.4 (p. 79) | Adelic comparison for tensors (`[AC]`, Thm. A.1): $P_v(T) \le H(T) + \lambda \log F_v(T)$ and $\sum_v n_v(\mathbb{E}P_v(T) - H(T)) \ge 0$. | Totally imaginary number field $K$, $\lambda > 0$. | None. | Missing | Deep cited theorem of `[AC]`. | Keep as external interface. | Part III applications. |
| `ATG-CH13-T13.5` Thm. 13.5 (p. 81) | Placewise choice theorem (`[ABC]`, Prop. 9.3): $H(X) \le \max_v H(Y_v) + w \log\frac{3}{2^\gamma - 1}$. | Follows from `ATG-CH13-CR13.4`. | None. | Missing | — | Requires `ATG-CH13-CR13.4` interface. | Ch. 15 *abc* conjecture. |

---

## Chapter 14 — The Leopoldt and Gross–Kuz'min conjectures

| ID & Section / theorem | Mathematical statement | Assumptions | Agda Counterpart | Coverage | Differences | Remaining work | Applications |
|---|---|---|---|---|---|---|---|
| `ATG-CH14-CR14.1` Cited 14.1 (p. 85) | Weak $p$-adic Schanuel conjecture for logarithms (`[LG]`, Thm. 1.1). | $\mathbb{Q}$-linearly independent $p$-adic logs of algebraic numbers. | None. | External claim; deferred | Cited research preprint (`[LG]`). | Out of scope for core constructive library; bitwise-inspection tensor model can be formalized separately. | Number theory. |
| `ATG-CH14-C14.1` Ch. 14 (pp. 85–87) | Bitwise inspection tensor and totally real cubic Leopoldt deduction from Cited 14.1. | Dirichlet's unit theorem, $p$-adic log kernel (`[LG]`, Lem. 2.1). | None. | Missing | — | Formalize elementary `transport of relations` (Prob. 14.4) over $\mathbb{Q}$. | Linear/algebraic independence. |

---

## Chapter 15 — The *abc* conjecture

| ID & Section / theorem | Mathematical statement | Assumptions | Agda Counterpart | Coverage | Differences | Remaining work | Applications |
|---|---|---|---|---|---|---|---|
| `ATG-CH15-CR15.1` Cited 15.1 (p. 89) | Classical *abc* conjecture (`[ABC]`): $c \le K_\epsilon \operatorname{rad}(abc)^{1+\epsilon}$. | Coprime positive integers $a+b=c$, $\epsilon > 0$. | None. | External claim; deferred | Cited research preprint (`[ABC]`). | Out of scope for direct proof. | Diophantine equations. |
| `ATG-CH15-C15.1` Ch. 15 (pp. 90–91) | Hidden-position test $X_m$ mapping guess wire $j$ to $D_{ABC}(m)$ ($\frac{1}{2}\log m$ gain). | Linearly independent $u, c$ and dual functional $f(u)=0, f(c)=1$. | None. | Missing | — | Straightforward finite tensor construction over any field. | ZK position/membership tests. |

---

## Chapter 16 — The Riemann hypothesis

| ID & Section / theorem | Mathematical statement | Assumptions | Agda Counterpart | Coverage | Differences | Remaining work | Applications |
|---|---|---|---|---|---|---|---|
| `ATG-CH16-CR16.1` Cited 16.1 (p. 94) | Extended Riemann hypothesis for Dedekind zeta functions (`[RH]`). | Number field $K$. | None. | External claim; deferred | Cited research preprint (`[RH]`). | Out of scope for direct proof. | Analytic number theory. |
| `ATG-CH16-C16.1` Ch. 16 (p. 95) | One-digit masking rank count: $y = u + q^m v$ with $c = v - b \pmod q$ gives rank gain $\log q$. | Prime $q$, $0 \le u < q^m$. | [`LinearAlgebra.ConditionalInformation`](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/LinearAlgebra/ConditionalInformation.agda) (`observation-count`); [`ZK.PerfectHiding`](../src/ZK/PerfectHiding.agda) (`perfect-hiding`). | Alternative approach | Agda formalizes the exact finite-field **rank/nullity hiding equivalence** (`\|im(A K_B)\| = 1 ⇔ rank [A;B] = rank B`) and conditional information count over $\mathbb{F}_q$. | Instantiate with the explicit $(u, c, y)$ masking matrix over $\mathbb{F}_q$ (Prob. 16.1, 16.5). | ZK masking & perfect hiding. |

---

## Chapter 17 — Schanuel's conjecture and odd zeta values

| ID & Section / theorem | Mathematical statement | Assumptions | Agda Counterpart | Coverage | Differences | Remaining work | Applications |
|---|---|---|---|---|---|---|---|
| `ATG-CH17-CR17.1` Cited 17.1 (p. 99) | Schanuel's conjecture (`[SC]`) and algebraic independence of odd zeta values (`[OZ]`). | $\mathbb{Q}$-linearly independent $z_1,\dots,z_m \in \mathbb{C}$. | None. | External claim; deferred | Cited research preprints (`[SC]`, `[OZ]`). | Out of scope for direct proof. | Transcendence theory. |
| `ATG-CH17-C17.1` Ch. 17 (pp. 100–101) | Vanishing-order filtration $F^j = \{f : t^j \mid f\}$ and mean order $\frac{1}{d+1}\sum_{j=1}^d \dim F^j = \frac{d}{2}$. | Polynomials of degree $\le d$. | [`Arithmetic.DeterminantGrading`](https://github.com/verify-right/agda-module-theory/blob/develop/src/Arithmetic/DeterminantGrading.agda), [`Arithmetic.MixedRadixJets`](../src/Arithmetic/MixedRadixJets.agda), [`Arithmetic.MultiplicityFootprint`](../src/Arithmetic/MultiplicityFootprint.agda), [`Reduction.Footprint`](https://github.com/verify-right/agda-polynomial-algebra/blob/develop/src/Reduction/Footprint.agda). | Partial | Agda has rich **constructive filtration/jet/footprint** machinery (Hasse jets, mixed-radix basis, total-degree/total-level footprints, mod-$G^r$ reduction) over any commutative ring, but not the mean-order identity $\sum_j \dim F^j$ for $F^j = (t^j)$. | Add 10-line counting lemma for mean vanishing order of a finite filtration. | Multiplicity codes, PQC/ZK (list decoding, FRI/STIR). |

---

## Concluding Analysis

### 1. Missing Foundational Results
* **General Multi-Site Tensor API:** Your Agda library excels at matrices, diagonal tensors (`Arithmetic.DiagonalTensor`), and Kronecker products (`Matrix.KroneckerRing`), but lacks a first-class multi-site tensor type with arbitrary flattenings $T_A$ and general restriction $X \le Y$.
* **Asymptotic Spectrum & Compatible Planar Systems:** Chapters 4–6 (`Mean width`, `Spectral points`, Strassen's duality `Cited 5.4`, `[EG]` compatible planar measurements `Cited 6.1`) and Chapters 9–10 (`[AT]` two-error theorem `Cited 9.2`, modular comparison `Cited 10.2`) are absent, largely because they rely on real analysis, $\log_2$, and non-constructive `CAT(0)` / separating-hyperplane theorems.
* **Exact Dyadic Two-Error Layer:** Definition 8.1 (`Y = Z + G + L`), the rank-1 impostor counterexample, and Theorem 8.2 (single-cut rank retention) are not yet formalized, even though the exact integer/Smith/Hadamard/AM–GM components are already proved.

### 2. Differences Between Mathematical Approaches
* **Constructive Algebra over Rings vs. Classical Analysis over $\mathbb{C}$:** The book relies heavily on $\mathbb{C}$, $\mathbb{R}$, $\log_2$, Frobenius norms, and non-constructive existence theorems (Strassen duality, `[EG]`, `[AC]`). Your Agda library works in `--safe --without-K` over **arbitrary commutative rings and finite fields $\mathbb{F}_q$**, replacing real logarithms with cleared-denominator integer inequalities (exemplified by `ATG-CH13-T13.3` / `Arithmetic.AdelicComparison` at integer scale $\ell$).
* **Strength of Algebraic Content:** Where both cover a topic (Vandermonde/Hermite interpolation, Hadamard's inequality, AM–GM, twisted trace, Smith-factor adelic comparison), your Agda developments are **algebraically and constructively stronger**—producing explicit two-sided inverses, certificates, and decision procedures rather than existence proofs.
* **Strength of Analytic/Geometric Coverage:** The book covers far more analytic and asymptotic ground (mean width, entropy, real error budgets, Part III conjectures), whereas your Agda library covers **much deeper algebraic/combinatorial structure** not in the book at all (Harder–Narasimhan series, Freyd categories, deletion/arrangement homology, basic perturbation lemma, Künneth theorem, Birkhoff valuations, multiplicity-code box duality).

### 3. Opportunities for Generalization
* **Extend `AdelicComparison` (`ATG-CH13-T13.3`) to Rational $\lambda = a/b$:** Rational powers inside sums require additional results; raising both sides alone does not cover every $\lambda \in \mathbb{Q}_{>0}$ without leaving $\mathbb{N}$.
* **Lift `VandermondeInverse` to Tensor-Power Interpolation (`ATG-CH05-T5.5`):** Your unit-separated Vandermonde inverse over any commutative ring generalizes Theorem 5.5 beyond $\mathbb{R}, \mathbb{C}$ to finite fields of sufficiently large characteristic.
* **Bridge `Arithmetic.MultiplicityBoxDuality` to Ch. 17 Filtrations:** Your footprint-injectivity and box-duality theorems are natural multivariate generalizations of the univariate vanishing-order filtration $F^j = (t^j)$ in Chapter 17.
