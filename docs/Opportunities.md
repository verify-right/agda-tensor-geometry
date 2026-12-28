* [Arithmetic tensor geometry](https://raw.githubusercontent.com/openai/math/main/preprints/Arithmetic-tensor-geometry-December-11-2026/paper.pdf) - OpenAI

Feng


### 4. Roadmap Changes Ranked by Usefulness & Implementation Effort (PQC, QEC, ZK)

| Rank | Item | Domain | Usefulness | Effort | Rationale |
| --- | --- | --- | --- | --- | --- |
| **1** | **Unify `Reduction.Footprint` + `Arithmetic.MultiplicityFootprint`** | **PQC / ZK** | High | Low | Closes the gap noted in `THEOREM-INDEX_2.md` for polynomials of arbitrary per-variable degree; directly strengthens multivariate interpolation/proximity bounds used in polynomial commitment schemes and multiplicity codes. |
| **2** | **Verify `.agda` signatures & add commit hashes to `THEOREM-INDEX_2.md`** | **All** | High | Low | Eliminates `Unverified correspondence` labels and enables reliable incremental diffs across publications. |
| **3** | **Expand `QEC.CSSCleaning` + `LinearAlgebra.LogicalSupport` to full CSS X/Z & subsystem codes** | **QEC** | High | Medium | Builds directly on the already-checked Freyd homology and logical-support rank law; high payoff for constructive QEC verification. |
| **4** | **Complete `Arithmetic.ConnectedSelector` bijection with `WidthBuckets` & `PayloadSplit`** | **ZK / PQC** | Medium | Low–Med | Finishes the combinatorial half of the width-bucket selector argument without requiring any real analysis or logarithms. |
| **5** | **Rational-exponent `Arithmetic.AdelicComparison`** | **PQC** | Medium | Medium | Extends the existing Smith-valuation comparison to fractional scales while staying fully constructive over $\mathbb{Z}/\mathbb{Q}$. |
| **6** | **Subset averaging for Feng §14.2 (`RestrictedKronecker`)** | **ZK / ML** | Low–Med | Medium | Advances the one explicit Feng §14.2 formalization; full Theorem 14.3 remains blocked on classical $\mathbb{R}$/SVD infrastructure. |

Open AI

### 4. Prioritized Roadmap (Ranked by Usefulness & Effort for PQC, QEC, and ZK)

| Priority | Item | Effort | Target Domain | Rationale |
|---|---|---|---|---|
| **1** | Instantiate `ZK.PerfectHiding` / `ConditionalInformation` on Eto's Example 4.1 (`ETO-S04-E4.1`) | Low | **ZK, QEC** | Concrete machine-checked masking/nonvanishing rank gain ($q^m \to q^{m+1} \to q^{m+2}$) over $\mathbb{F}_q$. |
| **2** | Add rational-exponent $\lambda = a/b$ upgrade to `Arithmetic.AdelicComparison` (`ETO-S05-T5.3`) and unit-test Example 5.1 matrix $U$ (`ETO-S05-E5.1`) | Low | **PQC** | Sharpens simultaneous $p$-adic + Hadamard bounds for integer/lattice matrices without introducing $\mathbb{R}$. |
| **3** | Formalize Eto's Proposition 9.1 abstract product-formula ledger (`ETO-S09-T9.1`) over $\mathbb{Q}$ | Low | **PQC, ZK** | Tiny reusable accounting lemma separating qualitative vs. entropic error/load regimes. |
| **4** | Formalize unitriangular Vandermonde basis change $Y^j \mapsto Y^s(Y^p-Y)^k$ (`ETO-S04-C4.1`) over $\mathbb{Z}$ | Low–Med | **PQC, ZK** | Connects `Arithmetic.VandermondeInverse` directly to $p$-adic column divisibility. |
| **5** | Formalize finite-truncation Dwork/Artin–Hasse exponential valuation bound (`ETO-S06-C6.6`) mod $p^N$ | Medium | **PQC** | Useful reusable $p$-adic arithmetic lemma over $\mathbb{Z}_{(p)}$. |
| **6** | Formalize univariate Stepanov–Bombieri vanishing-order lemma (`ETO-S03-C3.4`) and convolution slope separation (`ETO-S06-E6.1`) | Medium | **ZK, PQC** | Bridges `MultiplicityFootprint` / `MixedRadixJets` to multiplicity-code decoding and polynomial-separation gadgets. |

Book


### 4. Prioritized Roadmap (Ranked by Usefulness & Effort for PQC, QEC, and ZK)

| Priority | Item | Effort | Target Domain | Rationale |
|---|---|---|---|---|
| **1** | Wrap `Arithmetic.VandermondeInverse` into explicit addition-tensor restriction (`ATG-CH03-T3.2`) and `EqualitySelector` parity-check tensors (`ATG-CH03-C3.1`) | Low | **ZK, PQC** | Reuses existing `--safe` proofs; directly supports NTT/polynomial multiplication and equality-gate gadgets. |
| **2** | Instantiate `ZK.PerfectHiding` / `ConditionalInformation` on Ch. 16's masking table (`ATG-CH16-C16.1`) and add `ATG-CH15-C15.1` hidden-position test | Low | **ZK, QEC** | Gives concrete machine-checked hiding/masking lemmas and syndrome-style position decoders over $\mathbb{F}_q$. |
| **3** | Rational-exponent $\lambda = a/b$ upgrade of `Arithmetic.AdelicComparison` (`ATG-CH13-T13.3`) | Low | **PQC** | Sharpens simultaneous $p$-adic + Hadamard bounds for integer/lattice matrices without introducing $\mathbb{R}$. |
| **4** | Formalize `ATG-CH08-D8.1` (dyadic two-error record) + `ATG-CH08-T8.2` (single-cut rank retention) using existing `SmithMinor` + `hadamard-ℤ` + `AMGM` | Medium | **PQC, QEC** | Connects your existing exact integer linear algebra to error-tolerant rank lower bounds. |
| **5** | Define general multi-site tensor flattening $T_A$ and prove `ATG-CH02-T2.2` / `ATG-CH02-T2.3` over $\mathbb{F}_q$ | Medium | **QEC, ZK** | Foundation for multi-partite entanglement/CSS cleaning bounds (extending `QEC.CSSCleaning`) and tensor-code soundness. |
| **6** | Mean vanishing-order lemma for finite filtrations (`ATG-CH17-C17.1`) | Low | **ZK, PQC** | Connects directly to `MultiplicityFootprint` and `Reduction.Footprint` for multiplicity-code decoding. |

