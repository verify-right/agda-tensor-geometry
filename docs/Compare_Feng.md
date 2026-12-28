# Arithmetic Tensor Geometry and the Cost of Sharing Information

* [Arithmetic Tensor Geometry and the Cost of Sharing Information](https://arxiv.org/abs/2612.21913) - Pengbin Feng, arXiv:2612.21913

---

## Part I — Tensor Geometry (§§1–3)

### Chapter / Sections §§1–3

| Section / theorem | Mathematical statement | Assumptions | Agda Counterpart | Coverage | Differences | Remaining work | Applications |
| --- | --- | --- | --- | --- | --- | --- | --- |
| `FENG-P1-S2-2.3` Strassen's duality (§2.3) | $X \lesssim T \iff \phi(X) \le \phi(T)$ for all $\phi \in \mathcal{X}$; $\tilde{R}(T) = \max_{\phi \in \mathcal{X}} \phi(T)$, $\tilde{Q}(T) = \min_{\phi \in \mathcal{X}} \phi(T)$. | Finite tensors over a field; asymptotic spectral spectrum $\mathcal{X}$. | — | `Missing` | Not in `THEOREM-INDEX.md`. | Formalize asymptotic restriction/degeneration and spectral points, or a finite-support constructive analog. | Tensor rank lower bounds, algebraic complexity. |
| `FENG-P1-S2-2.6` GHZ $\leftrightarrow$ W rates (§2.6) | Asymptotic SLOCC conversion rates: $G \to W$ at rate $1$, $W \to G$ at rate $h_2(1/3)$. | Complex 3-partite tensors; asymptotic conversion (Vrana–Christandl `[84]`). | — | `Missing` | Not in `THEOREM-INDEX.md`. | Formalize binary entropy and tripartite degeneration bounds. | Quantum entanglement, QEC state conversion. |
| `FENG-P1-S3-3.1` Half-perimeter theorem (§3.1) | Compatible Euclidean spectral prices exist on $\mathbb{R}^2$ satisfying $H(D_I(d)) = \Delta(I)\log_2 d$ and $H(\bigotimes_\nu D_{I_\nu}(d_\nu)) = \sum_\nu \Delta(I_\nu)\log_2 d_\nu$. | Planar geometry $\mathbb{R}^2$; real-valued $\log_2$ (`[38, Theorems 1.1 and 5.3]`). | [`Arithmetic.Profile`](https://github.com/verify-right/agda-module-theory/blob/develop/src/Arithmetic/Profile.agda), [`Arithmetic.Domination`](https://github.com/verify-right/agda-module-theory/blob/develop/src/Arithmetic/Domination.agda), [`Arithmetic.Matching`](https://github.com/verify-right/agda-module-theory/blob/develop/src/Arithmetic/Matching.agda), [`Arithmetic.Hall`](https://github.com/verify-right/agda-module-theory/blob/develop/src/Arithmetic/Hall.agda), [`Arithmetic.HallGeneral`](https://github.com/verify-right/agda-module-theory/blob/develop/src/Arithmetic/HallGeneral.agda), [`Arithmetic.Tensor`](../src/Arithmetic/Tensor.agda), [`Arithmetic.TailCount`](https://github.com/verify-right/agda-module-theory/blob/develop/src/Arithmetic/TailCount.agda), [`Arithmetic.DiagonalNecessity`](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/Arithmetic/DiagonalNecessity.agda), [`Arithmetic.DiagonalSufficiency`](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/Arithmetic/DiagonalSufficiency.agda), [`Arithmetic.DiagonalCriterion`](https://github.com/verify-right/agda-module-theory/blob/develop/src/Arithmetic/DiagonalCriterion.agda), [`Arithmetic.DiagonalRestriction`](../src/Arithmetic/DiagonalRestriction.agda), [`Arithmetic.DiagonalTensor`](../src/Arithmetic/DiagonalTensor.agda) | `Unverified correspondence` | Agda formalizes discrete diagonal-tensor restriction over $\mathbb{Z}$ (order $\ge 2$, copy-cost `as ⊴[r] S`) via cumulative profiles and Hall matchings; no real $\log_2$, Euclidean metric, or half-perimeter $\Delta(I)$. | Connect discrete domination profiles to real-valued spectral prices; verify `.agda` signatures. | Entanglement sharing, tensor cost bounds. |
| `FENG-P1-S3-3.1b` Sum-of-branches inequality (3.1) | For $\Delta(S) > 0$, $H(\sum_{a=1}^m T_a) \le \Delta(S)\log_2 \sum_{a=1}^m 2^{H(T_a)/\Delta(S)} \le \max_a H(T_a) + \Delta(S)\log_2 m$. | Direct-sum rule, monotonicity, $\Delta(S) > 0$. | [`Arithmetic.WireRewrite`](https://github.com/verify-right/agda-fermions/blob/develop/src/Arithmetic/WireRewrite.agda), [`Arithmetic.WireRewriteExamples`](../src/Arithmetic/WireRewriteExamples.agda), [`Arithmetic.WidthBuckets`](../src/Arithmetic/WidthBuckets.agda), [`Arithmetic.ConnectedSelector`](../src/Arithmetic/ConnectedSelector.agda), [`Arithmetic.PayloadSplit`](../src/Arithmetic/PayloadSplit.agda), [`Arithmetic.SelectorCount`](../src/Arithmetic/SelectorCount.agda) | `Unverified correspondence` | Agda covers the combinatorial selector/width-bucket core (rewrite substitution, connectedness $\implies$ constant selector, payload splitting, constant-selector sum); no real log-sum-exp inequality or counting bijection between consistent assignments and branch sequences. | Formalize the consistent-assignment $\leftrightarrow$ branch-sequence bijection and a rational/integer version of the sum-of-branches bound. | PQC/ZK circuit cost accounting, tensor network contraction. |
| `FENG-P1-S3-3.7` Fidelity bound (§3.7) | For normalized $ | GHZ_q\rangle$ from edge pairs of total cost $C$, $F \le \min\{1, 2^{C/\Delta(S)}/q\}$. | Derived from `[39, Theorems 5.8 and 8.3]`; real-valued norms. | — | `Missing` | Not in `THEOREM-INDEX.md`. | Requires formalizing the correlation/two-error inequality first. |

---

## Part II — Finite Precision & Adelic Comparison (§§4–6)

### Chapter / Sections §§4–6

| Section / theorem | Mathematical statement | Assumptions | Agda Counterpart | Coverage | Differences | Remaining work | Applications |
| --- | --- | --- | --- | --- | --- | --- | --- |
| `FENG-P2-S4-4.3a` Determinant rank bound (§4.3) | If $I_r = Z + G + L$ with $|L| _F \le \varepsilon\sqrt{r}$ ($0 \le \varepsilon < 1$), $Z \in 2^{-b}\mathbb{Z}$, $G \in 2^q\mathbb{Z}$ ($b \ge 0, q \ge 1$), then $\operatorname{rank}(Z)/r \ge (1-\varepsilon^2)\frac{q - \log_2(1+\varepsilon)}{q+b}$. | Real/integer matrices, Frobenius norm $|L|_F$, self-contained proof refining `[39, Thm 2.1]`. | `Arithmetic.DeterminantBudget`, `SmithDeterminant`, `SmithValuation`, `SmithBudget`, `DeterminantRowPower`, `DeterminantGrading`, `DeterminantValuation`, `Matrix.IntegerHadamard`, `Arithmetic.SmithHadamard` | `Unverified correspondence` | Agda proves Smith normal form determinant/valuation budgets and integer Hadamard bounds (`hadamard-ℤ`, `index-bound`, `prime-bound`) over $\mathbb{Z}$ (base $p \ge 2$; `SmithValuation` needs $p$ prime); no Frobenius-norm perturbation $L$ or real $\log_2$. | Formalize rational/interval arithmetic bounds for Hadamard + perturbation $I_r = Z + G + L$. | Finite-precision rank lower bounds, PQC lattice/coding hardness. |
| `FENG-P2-S4-4.3b` Two-error theorem (4.3) | For $Y = Z + G + L$ with $\alpha = \log_2(1+3\varepsilon)$, $\beta = b/(b+q)$, if $\alpha + \beta < 1$, then $(1-\alpha-\beta)[w(Y)-P(Z)] \le (\alpha+\beta)\operatorname{diam}(S)\log_2 D_Y + \Delta(S)\log_2 3$. | `[39, Thm 1.1, Eq. (1.1)]`; real $\log_2$, Frobenius error. | — | `Missing` | Not in `THEOREM-INDEX.md`. | Build on determinant rank bound and planar spectral price definition. | Neural/modular approximation lower bounds. |
| `FENG-P2-S4-T4.1` Theorem 4.1 | If $Y^{\otimes n} = Z_n + G_n + L_n$ with $b_n/q_n \to 0$ and $|L_n| _F/ |Y|_F^n \to 0$, then $\liminf_n P(Z_n)/n \ge w(Y)$. | Planar specialization of `[39, Cor. 1.2]`; asymptotic limits over $\mathbb{R}$. | — | `Missing` | Not in `THEOREM-INDEX.md`. | Requires asymptotic `liminf` infrastructure and two-error theorem (4.3). | Asymptotic tensor cost lower bounds. |
| `FENG-P2-S5-5.1` Adelic comparison (5.1)–(5.3) | Over a totally imaginary number field $K$, $\exists H, P_v$ with $P_v(T) \le H(T) + \lambda\log F_v(T)$ and $\sum_v n_v(\mathbb{E}P_v(T) - H(T)) \ge 0$, implying $0 \le \sum_v n_v \mathbb{E}g_v \le \lambda h_F(T)$. | Totally imaginary number field $K$; real $\lambda$, logarithms (`[43, Thm A.1]`). | [`Algebra.AMGM`](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/Algebra/AMGM.agda), [`Algebra.SelectedSum`](https://github.com/verify-right/agda-module-theory/blob/develop/src/Algebra/SelectedSum.agda), [`Arithmetic.SmithAMGM`](https://github.com/verify-right/agda-module-theory/blob/develop/src/Arithmetic/SmithAMGM.agda), [`Algebra.LocalMean`](https://github.com/verify-right/agda-module-theory/blob/develop/src/Algebra/LocalMean.agda), [`Arithmetic.AdelicComparison`](https://github.com/verify-right/agda-module-theory/blob/develop/src/Arithmetic/AdelicComparison.agda), [`Arithmetic.SmithPivotValuation.Comparison.adelic-comparison`](https://github.com/verify-right/agda-module-theory/blob/develop/src/Arithmetic/SmithPivotValuation.agda) | `Unverified correspondence` | Agda proves ATG book Thm 13.3 at **integer scale $\ell$** over a finite list of distinct primes, denominators cleared and raised to power $2q$, instantiating $e_{p,j} = v_p(d_j)$ with no extra hypothesis; **real $\lambda$, logarithms, and number fields are not formalized**. | Generalize from $\mathbb{Z}$/finite prime list to number fields/S-integers; add rational/real log bounds. | Height bounds, PQC arithmetic geometry. |
| `FENG-P2-S6-6.3` Matrix multiplication exponent (§6.3) | $\omega_F = 9/4$ over every field $F$ (formal circuits); $q \ge \lceil n^{9/4}/2\rceil$ for $n \ge 2$. | Formal circuits; `[44, 31, 2, 45]`. | — | `Missing` | Not in `THEOREM-INDEX.md`. | Not targeted by current Agda development. | Algebraic complexity. |
| `FENG-P2-S6-6.4` Sunflower bound (§6.4) | For fixed $r \ge 3$, a family of sets of size $\le k$ with no $r$-petal sunflower has size $\le B_r^k$. | `[46, Theorem 1.1]`. | — | `Missing` | Not in `THEOREM-INDEX.md`. | Out of current scope. | Combinatorics, circuit lower bounds. |
| `FENG-P2-S6-6.5` Algebraic circuit separations (§6.5) | Strict inclusions $\mathrm{VF} \subsetneq \mathrm{VBP} \subsetneq \mathrm{VP} \subsetneq \mathrm{VNP}$ over every field. | `[47, 48]`. | — | `Missing` | Not in `THEOREM-INDEX.md`. | Out of current scope. | Algebraic complexity. |

---

## Part III — Number Theory (§§7–9)

### Chapter / Sections §§7–9

| Section / theorem | Mathematical statement | Assumptions | Agda Counterpart | Coverage | Differences | Remaining work | Applications |
| --- | --- | --- | --- | --- | --- | --- | --- |
| `FENG-P3-S7-T7.1` *abc* conjecture (Thm 7.1) | $\forall \varepsilon > 0, \exists K_\varepsilon$: coprime $a+b=c \implies c \le K_\varepsilon \operatorname{rad}(abc)^{1+\varepsilon}$. | Proposed proof `[40, Theorem A]`. | — | `Missing` | Not in `THEOREM-INDEX.md`. | Out of scope for current constructive library. | Number theory. |
| `FENG-P3-S7-7.2` Mason–Stothers (§7.2) | Coprime nonzero $f+g=h \in \mathbb{C}[t]$ not all constant $\implies \max(\deg f,\deg g,\deg h) \le s-1$. | Classical proof via Wronskian. | — | `Missing` | Not in `THEOREM-INDEX.md`. | Could be formalized constructively over discrete fields using `Polynomial.ListRing` / derivatives. | Function-field arithmetic. |
| `FENG-P3-S7-7.6` Vojta / Bombieri–Lang / Zilber–Pink (§§7.6–7.7) | Truncated height inequality, strong Bombieri–Lang, degree bound on optimal subvarieties. | `[53, 54]`. | — | `Missing` | Not in `THEOREM-INDEX.md`. | Out of scope. | Arithmetic geometry. |
| `FENG-P3-S8-T8.1` ERH (Thm 8.1) | Every zero $s$ of $\zeta_K(s)$ in $0 < \operatorname{Re}(s) < 1$ satisfies $\operatorname{Re}(s) = 1/2$. | Proposed proof `[41, Theorem 1.1]`. | — | `Missing` | Not in `THEOREM-INDEX.md`. | Out of scope. | Analytic number theory. |
| `FENG-P3-S9-T9.1` Schanuel (Thm 9.1) | $\operatorname{trdeg}_{\mathbb{Q}}\mathbb{Q}(z_1,\dots,z_m,e^{z_1},\dots,e^{z_m}) \ge r$. | Proposed proof `[42, Theorem 1.1]`. | — | `Missing` | Not in `THEOREM-INDEX.md`. | Out of scope. | Transcendence theory. |
| `FENG-P3-S9-9.11` Mumford–Tate, MZVs, $p$-adic logs (§§9.11–9.13) | $G_l = \mathrm{MT}(A)_{\mathbb{Q}_l}$; algebraic independence of $\pi, \zeta(3), \dots$ and $p$-adic logs. | `[55, 56, 57, 58, 59]`. | — | `Missing` | Not in `THEOREM-INDEX.md`. | Out of scope. | Arithmetic geometry. |
| `FENG-P3-S9-9.14` Irrationality exponent of $\pi$ (§9.14) | $\mu(\pi) = 2$ (from $ | q\pi - p | \ge H^{-1-\varepsilon}$). | Proposed proof `[50, Thm 1.1]`; Lean check reported in Sutherland `[79]`. | — | `Missing` | Not in `THEOREM-INDEX.md`. |

---

## Part IV — Model Design & Verification (§§10–13)

### Chapter / Sections §§10–13

| Section / theorem | Mathematical statement | Assumptions | Agda Counterpart | Coverage | Differences | Remaining work | Applications |
| --- | --- | --- | --- | --- | --- | --- | --- |
| `FENG-P4-S11-11.1` Decidability of $\mathbb{R}_{\exp}$ (§11.1) | Real Schanuel's conjecture $\implies$ decidability of $\operatorname{Th}(\mathbb{R}, 0, 1, +, \cdot, <, \exp)$. | Macintyre–Wilkie `[32]`, `[42, Cor. 1.4]`. | — | `Missing` | Not in `THEOREM-INDEX.md`. | Out of scope. | Formal verification. |
| `FENG-P4-S12-12.3` Correlation inequality (12.3) | For nonzero real $X$ and $\gamma = | \langle X,Y\rangle | /( |X|_F|Y|_F) > 0$, $w(Y) \le P(X) + \Delta(S)\log_2(\gamma^{-2})$. | `[39, Theorems 5.8 and 8.3]`. | — | `Missing` | Not in `THEOREM-INDEX.md`. |
| `FENG-P4-S12-12.4` 3-way matching bound (12.4) | On unit equilateral triangle, $\gamma^2 \le \min\{1, d^{-1}\sum_{a=1}^M (r_a s_a t_a)^{2/3}\}$. | Derived from (12.3) and (3.1). | — | `Missing` | Not in `THEOREM-INDEX.md`. | Depends on (12.3). | Attention/matching architectures. |
| `FENG-P4-S12-12.7` Crossed-match bound & optimum (§12.8) | For $Y_{ijkl} = \mathbf{1}\{i=k\}\mathbf{1}\{j=l\}$, $X = U_{ij}V_{kl} + R_{il}S_{jk}$: $\gamma^2 \le \min\{1, 2d^{1-\sqrt{2}}\}$, slice bound $2/d$, exact real optimum $4/d^2$ ($d \ge 2$). | Real optimum proved in Appendix A (not in excerpt). | — | `Missing` | Not in `THEOREM-INDEX.md`. | Depends on (12.3). | Attention head verification. |
| `FENG-P4-S12-P12.1` Proposition 12.1 | For $X = \sum_{s=1}^d U^{(s)}V^{(s)} + RS$ ($d=2^n$): $\gamma^2 \le \min\{1, 2d^{(3-\sqrt{10})/2}\}$; modular decoding limit $\ge (2^\kappa - 1)/3$. | Uses (12.3) and (4.3). | — | `Missing` | Not in `THEOREM-INDEX.md`. | Depends on (4.3) and (12.3). | Neural architecture separation. |
| `FENG-P4-S13-13.1` Eckart–Young weighted compression (13.1) | $\min_{\operatorname{rank} S \le r} \mathbb{E}|Tx - Sx| _2^2 = \sum_{i>r} \sigma_i(T\Sigma^{1/2})^2$. | Standard SVD theorem over $\mathbb{R}$. | — | `Missing` | Not in `THEOREM-INDEX.md`. | Requires real SVD / spectral theorem. | Low-rank compression. |
| `FENG-P4-S13-P13.1` Proposition 13.1 | Under product law $\mu = p \otimes q \otimes r$, $\mathcal{E}_\mu(X) \ge \sum_{h>K} \lambda_h$ for $K = \sum_a k_a$, tight for path branches. | Self-contained in Feng. | — | `Missing` | Not in `THEOREM-INDEX.md`. | Requires SVD / weighted compression. | Tensor compression. |

---

## Part V — Neural Computation (§§14–16)

### Chapter / Sections §§14–16

| Section / theorem | Mathematical statement | Assumptions | Agda Counterpart | Coverage | Differences | Remaining work | Applications |
| --- | --- | --- | --- | --- | --- | --- | --- |
| `FENG-P5-S14-P14.1` Proposition 14.1 (and §14.2 rank count) | For $X_{ijkl} = \sum_{a=1}^m A_{ij}^a B_{kl}^a + \sum_{c=1}^v C_{il}^c D_{jk}^c$ with $mv = o(d^2)$, $q \ge 1$, $b/q$ bounded, infimum of relative modular error $\to 1$. | Self-contained using §4.3 determinant bound; rank count $m + v r^2$ in §14.2. | [`LinearAlgebra.RankSum`](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/LinearAlgebra/RankSum.agda), [`LinearAlgebra.RestrictedKronecker`](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/LinearAlgebra/RestrictedKronecker.agda) (agda-linear-algebra): `rank-stack`, `rank-add`, `rank-through`, `rank-banks`, `restricted-rank` | `Unverified correspondence` | Agda explicitly cites Feng §14.2 and gives the algebraic rank count `m + v·r²` (`rank-banks`, `restricted-rank`). **Not formalized:** averaging over label subsets, singular-value error bound, and asymptotic modular error $\to 1$. | Inspect `.agda` signatures; formalize subset averaging and link to §4.3 determinant bound. | Neural/modular rank lower bounds, ZK arithmetic circuits. |
| `FENG-P5-S14-P14.2` Proposition 14.2 | At $m = v = d$, a single integral parameter choice simultaneously meets or exceeds every coordinate submatrix rank bound of $Y$ over $\mathbb{R}$. | Self-contained in Feng. | — | `Missing` | Not in `THEOREM-INDEX.md`. | Construct explicit integer matrices and check submatrix ranks. | Tightness of rank bounds. |
| `FENG-P5-S14-L14.3a` Lemma 14.3a | Planar two-error bound with gathering excess $\chi$: $\theta[w - P(Z)] \le \alpha K_L + \beta K_G + \Delta h(\theta,\alpha,\beta)$. | `[39, Thms 5.8 and 8.1]` (excluded from Lean checks `[60]`). | — | `Missing` | Not in `THEOREM-INDEX.md`. | Requires planar spectral prices and real entropy $h$. | Tensor-power amplification. |
| `FENG-P5-S14-L14.3b` Lemma 14.3b | Fixed-modulus tensor-power amplification ($\chi = 0$): $(t_k - \alpha_k)(\Lambda - \Delta\log_2 k) \le \Delta h(t_k - \alpha_k, \alpha_k, 1-t_k)$. | Derived from Lemma 14.3a. | — | `Missing` | Not in `THEOREM-INDEX.md`. | Depends on Lemma 14.3a. | Fixed-modulus error limits. |
| `FENG-P5-S14-T14.3` Theorem 14.3 | For $d = 2^n$, $\log_2 m \le \rho n + o(n)$, $\log_2 v \le \sigma n + o(n)$, $b/q$ bounded: $\rho^2 + \sigma^2 < 4 \implies \mathcal{E}_n \to 1$; exact integer recovery on $\rho^2 + \sigma^2 = 4$. | Uses Lemmas 14.3a–b and `[38, Thm 4.1]`. | — | `Missing` | Not in `THEOREM-INDEX.md`. | Depends on Lemmas 14.3a–b. | Neural computation phase transition. |
| `FENG-P5-S14-C14.4` Corollary 14.4 | Same limit $\mathcal{E}_n \to 1$ whenever $\limsup_n \frac{\log_2(1+b/q)}{n} < g/\Delta$. | From Lemma 14.3b. | — | `Missing` | Not in `THEOREM-INDEX.md`. | Depends on Lemma 14.3b. | Modular error thresholds. |
| `FENG-P5-S15-P15.1` Proposition 15.1 | For $W, T$ with identical flattening spectra, at $m = v = \lfloor d^{6/5}\rfloor$, $2 \le q = b \le \lfloor n/16\rfloor$, exact modular error of $T$ is $0$ while infimum for $W \to 1$. | Uses Theorem 14.3 & binomial bound. | — | `Missing` | Not in `THEOREM-INDEX.md`. | Depends on Theorem 14.3. | Spectral blindness separation. |
| `FENG-P5-S16-P16.1` Proposition 16.1 | Simultaneous zero reachability for variable-value 2-position attention heads $\equiv_p$ existential real exponential feasibility. | Self-contained, unconditional proof. | — | `Missing` | Not in `THEOREM-INDEX.md`. | Out of current scope. | Transformer verification. |
| `FENG-P5-S16-P16.2` Proposition 16.2 | $\operatorname{rank}_{\mathbb{R}} M(u) = \operatorname{rank}_{\mathbb{Q}(z)} M(z)$ for all rational affine $M$ $\iff$ $u$ is algebraically independent; real Schanuel implies this for $u_{j+1} = \sigma(u_j)$. | Schur complement + induction; real Schanuel for application. | — | `Missing` | Not in `THEOREM-INDEX.md`. | The algebraic equivalence half could be formalized over discrete fields; the sigmoid half requires real Schanuel. | Rank stability in neural networks. |

---

## Conclusions & Strategic Recommendations

### 1. Missing Foundational Results (Blocking Feng Formalization)

* **Real & analytic layer:** Constructive or axiomatized $\mathbb{R}$, $\log_2$, Frobenius norm $\|L\|_F$, singular value decomposition (SVD), and asymptotic limits (`liminf`, `limsup`, $o(n)$).
* **Planar spectral geometry:** Euclidean half-perimeter $\Delta(I)$, compatible spectral prices, and Strassen's duality over $\mathbb{C}$.
* **Finite-precision perturbation theorem:** Linking the existing $\mathbb{Z}$ Smith normal form / Hadamard bounds to additive Frobenius error $Y = Z + G + L$ (Feng §4.3).
* **Number fields & $S$-integers:** Extending `Arithmetic.AdelicComparison` beyond $\mathbb{Z}$ and finite lists of rational primes to totally imaginary number fields $K$.

### 2. Differences Between Mathematical Approaches

* **Constructive discrete algebra vs. classical real analysis:** `THEOREM-INDEX.md` is strictly constructive (`--safe --without-K`, no postulates), working over $\mathbb{Z}$, commutative rings, and finite fields $\mathbb{F}_q$ with executable `refl` witnesses. Feng (`2612.21913v1`) operates in classical analysis over $\mathbb{R}$ and $\mathbb{C}$ using logarithms, SVD, and asymptotic limits.
* **Direct algebraic solvers vs. dimension counting:** In `MultiplicityBoxDuality` and `HermiteTop`, Agda constructs explicit inverses and solves triangular systems rather than relying on non-constructive dimension counts or graded-lex orderings.
* **Proof assistant alignment:** Feng references **Lean** (`[60]`, Sutherland `[79]`) for narrow checks while explicitly excluding general tensor bounds; the Agda repository targets a broader foundational stack of lattices, Freyd categories, arrangement homology, and coding theory.



### 3. Opportunities for Generalization

* **Exact algebraic core of §14.2:** Investigate generalizations of `LinearAlgebra.RankSum` / `RestrictedKronecker` (`m + v·r²`) from finite fields $\mathbb{F}_q$ to explicitly specified ring classes. Smith normal form requires additional hypotheses; field rank does not generalize unchanged to arbitrary commutative rings.
* **Integer/rational adelic comparison:** Generalize `Arithmetic.AdelicComparison` from integer scale $\ell$ to rational exponents $\ell/m$ (requires a separate proof controlling fractional powers and their interaction with sums).
* **Discrete two-error bound:** Formulate a purely rational/integer version of Feng's determinant rank bound (§4.3) using `Matrix.IntegerHadamard` and explicit rational upper bounds on $\|L\|_F^2$.
* **Multiplicity code reduction mod $G^r$:** Combine `Reduction.Footprint` with `Arithmetic.MultiplicityFootprint` to remove the per-variable degree restriction ($\lt  D = rs$).
