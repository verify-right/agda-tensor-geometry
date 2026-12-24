# Euclidean realization of the list width `PairL`: inventory

Branch `atg-euclid-inventory` (from `develop`). Read-only investigation: no Agda was checked, no Agda module was added.
Status words: **proved** = Agda declaration exists on develop; **numerical** = Python evidence (`examples/python/euclid_direction_weights.py`); **conjecture** = neither.

## 0. The target

`Arithmetic.WListPair` (parameters `G L S D H ℓ isℓ`, see module header):

    PairL : Set
    PairL = DP.Pair WP.wL WP.wL-members
    -- Pair w = ∀ {C x y b} → b ∈ C → (w (x ∷ y ∷ C) + w C) ≤ (w (x ∷ C) + w (y ∷ C))
    pairL→ListPrice : WP.AddPoint → PairL → ListPrice WP.wL

`wL : List Point → V` is `WidthMask.wList` (half the ℓ-perimeter of the hull polygon, values in the group `G`). `wL-members` says equal member sets give equal width. `Point = ℚ × ℚ`.
`Arithmetic.DirectionalWidth.wDir D A = Σ_{(u,c)∈D} c · wid u A` is ℚ-valued, with `wid u A = max⟨u,A⟩ − min⟨u,A⟩`.

## 1. `CircleIntegral`

- `src/Arithmetic/CircleIntegral.agda`, `module Interface (G) (S : Scaling G) (ℓ : Vec → Carrier G)`, `record CircleIntegral : Set₁`.
- Fields: `Integrand, ev, 𝟎, _⊕_, _•_, flip, absd, lin, supp`, evaluation laws `ev-𝟎 ev-⊕ ev-• ev-flip ev-absd ev-lin ev-supp`, and `∮, ∮-ext, ∮-add, ∮-scale, ∮-flip, ∮-absd : ∮ (absd e) ≡ four ⊙ ℓ e`.
- Derived under `Laws`: `∮-𝟎`, `translation-invariance`, mean-width integral, `bridge : ½ ⊙ ∮ h_P ≡ ½ ⊙ perimeter`.
- **Populated only by the degenerate ℓ = 0 instance** `toy` in `CircleIntegralExample.agda`. No client in `src` (`rg CircleIntegral src`: only itself and its example). The plan report `plan/reports/ATG_constructive_infrastructure_reviewed.md` (lines 35, 198–207, 294, 350) agrees: Phase 2 (π-free rational-parametrization FTC over `Rad`) is optional and not started; the polygon identity `W = ½·perimeter` is already proved without any integral.
- Relevance for `PairL`: none required. The A.10 chain consumes `wL`, not `∮`. A `CircleIntegral` would only identify `wL` with Eto's analytic width.

## 2. Rational circle parametrization, Pythagorean directions

- `rg 'Pythagor|tangent|half.angle|unit circle|rational.*circle|Farey|Stern' src`: no module with the parametrization t ↦ ((1−t²)/(1+t²), 2t/(1+t²)), no tangent half-angle, no Stern–Brocot/Farey enumeration, no enumeration of rational points of the circle. The only mentions are comments (`EuclideanDirections`, `EuclideanDirectionsInstances`, `EuclidLength`, `CircleIntegral`, `EuclidNewtonExample`).
- Existing Pythagorean material: six hand-listed directions (`t₁…t₆`, triples (3,4,5)) in `EuclideanDirectionsInstances`. `EuclidLength.IsLength v ℓ` stores a square-root witness (0 ≤ ℓ, ℓ² = ‖v‖²); Pythagorean triples are examples.
- `examples/python/circle_direction_sums.py` (uniform angle grid, floats) and the plan report's Phase 2 sketch (antiderivative `G(t) = (2e₁t + e₂(t²−1))/(1+t²)`, breakpoints in `Rad`) are the only parametrization material. Not formalised.
- **Missing**: any rational-circle module. It is not needed for the per-instance route below.

## 3. What exists for Euclid

| Item | Module, declaration, statement | Status |
|---|---|---|
| `Rad` | `RadicalUnion.Rad`, `Rad-embedding` (directed union of ℚ(√p₁…√pₖ); ordered domain, decidable order) | proved |
| roots | `RadicalUnionRoots.rad-hasRoots : HasRoots Rad Rad-embedding`; `rad-noinf` | proved |
| total lengths | `rad-total-length : ∀ v → Σ Rad (IsLenK v)` (a ≥ 0, a² = ι‖v‖²) | proved |
| measured | `A10Union.measured-rad : RatHull Z → Measured Rad Rad-embedding R`; `A10RadFinal`, `A10AllFinal4` (A.10 over Rad with `ℓ e = proj₁ (rad-total-length e)`) | proved, conditional on `P`, `nc-case`, `col-case` there |
| ℚ lengths | `EuclidLength`: `sqrt-unique, sqrt-monotone, lagrange, triangle, scale-length, segment-lengths` | proved |
| support | `SupportFunction`: `IsMax, max-exists, support-union, support-mono, support-inter, support-sub` (ℚ) | proved |
| directional width | `DirectionalWidth`: `Weights = List (Point × ℚ)`, `wDir`, `wDir-hull`, `wDir-point`, `wDir-mono`, a `ListPrice` for every nonnegative `D` (hull invariance, point, grows, sub) | proved (ℚ weights, ℚ values) |
| Cauchy for polygons | `ProjectionChain.projection-width-twice` (unimodal projection chain of an angle-sorted polygon: Σ|⟨u,eᵢ⟩| = 2·width); `HullPolygon.hullPolygon` (every nonempty list has a certified angle-sorted `Polygon` with `conv L = conv (vertices p (edges P))`, singleton/segment/collinear included); `ZonogonWidth.wDir-vertices : wDir D (vertices p (edges P)) ≡ ½ * sumL (map (cab D) (edges P))` with `cab D e = Σ c·|⟨u,e⟩|` | proved |
| calibration | `EuclideanDirections.Calibrated D κ T = All (cab D t ≡ κ) T`; `cab-scale`; `wDir-euclid : Calibrated D κ T → edges P ≡ map edgeOf Es → All (proj₁ x ∈ T) Es → wDir D (vertices p (edges P)) ≡ ½ * (κ * Σ|λᵢ|)`; `wDir-halfPer` (κ = 1) | proved (ℚ; rational unit directions only) |
| instances | `EuclideanDirectionsInstances.calibrated-2 : Calibrated D2 1ℚ T2` (axes), `calibrated-6 : Calibrated D6 1ℚ T6` (weights 1/3, 5/21), by `refl` | proved |
| scripts | `examples/python/zonogon_calibration.py` (exact Fractions: T2, T6 residuals and random zonogons), `circle_direction_sums.py`, `reports/fan-diminishing-identity.py` (ℓ¹, ℓ^∞ pointwise identity; Euclid needs a measure) | numerical |

`ZonogonWidth.wDir-vertices` already contains the "cyclic order and projection variation" step for ℚ-weights: it turns `wDir` of a hull into a sum over edges.

## 4. Per-instance calibration for Euclid

### 4.1 The linear system

Fix one instance of `Pair`: C, x, y. The four hulls conv(C), conv(x∷C), conv(y∷C), conv(x∷y∷C) have edges among the pairwise differences of the points. Let E be the set of their edge vectors (primitive integer vectors after scaling by homogeneity), t = e/‖e‖. Unknown weights c_u ≥ 0 on a direction set D:

    (CAL)   Σ_{u∈D} c_u |⟨u,t⟩| = 1     for every t ∈ T = {e/‖e‖ : e ∈ E}.

Equivalently, with rational directions u ∈ D ⊂ ℚ² and unnormalised edges: Σ_u c_u |⟨u,e⟩| = ‖e‖ for e ∈ E. The matrix |⟨u,e⟩| is rational and only the right-hand side ‖e‖ ∈ Rad is irrational. A basic solution is c_B = M_B⁻¹ (‖e‖)_e, a ℚ-linear combination of norms with rational coefficients; its sign is decidable in `Rad`. So the weights live in `Rad`, the directions and the points stay rational.

If (CAL) holds, `wDir-euclid` gives wL = wDir D on all four hulls, and `Pair` for `wL` follows from the pointwise `support-sub`. Calibration is needed only on these four hulls.

### 4.2 Results (script `examples/python/euclid_direction_weights.py`, seeds fixed)

- **Square case D = T is not enough.** Random integer point sets (386 instances): the system |⟨t_i,t_j⟩| c = 1 is solvable in 200, with nonnegative solution in 23 (extreme negative weight about −4·10³¹, near-singular). Rational Pythagorean unit directions, exact Fractions (300 subsets of 2–7 directions): solvable 89, nonnegative 62; negative-weight examples are printed. So "the weights are the edge directions" fails; extra directions are needed.
- **Enlarged D works.** With D = T plus a uniform grid of g directions (float LP): infeasible instances out of 386: g = 24: 17, g = 96: 0, g = 384: 0. A pool of all Pythagorean directions of triples with m < 6: feasible for 300/300 random subsets of Pythagorean T.
- **Rational directions, Rad weights (4.1).** Primitive integer directions with coordinates ≤ N: infeasible out of 386: N = 4: 39, N = 8: 5, N = 16: 0. Caveat: at N = 16 the edge vectors themselves lie in D, which helps; N = 8 shows the effect without it.
- `T6/D6` residuals are exactly 1 (reproduces `calibrated-6`).
- Sanity of the exact side: all solves for rational unit directions use `Fraction`; for general rational points the unit directions are irrational, so those tests (A, C, D, E) are floating point and say nothing about exactness.

### 4.3 Mathematical status

- Existence over ℝ of a finitely supported measure with (CAL): **conjecture backed by a sketch and numerics**, not formalised. Sketch: the uniform measure on the half circle satisfies ∫|⟨u,t⟩| dθ = 2 for all unit t (Cauchy–Crofton, Schneider §5.3), so the vector (1,…,1) lies in the convex hull of the curve u ↦ (|⟨u,t_i⟩|)ᵢ; Carathéodory gives at most |T|+1 atoms. That is an existence argument with real directions and is not constructive.
- A constructive finite certificate needs D rational and weights in `Rad`. Nonnegativity of an LP basic solution is a finite check in `Rad`. That a sufficiently fine rational grid always makes (CAL) feasible is **conjecture** (supported by the experiments: feasible once the grid is fine enough). A certificate (D, c, positivity) per instance avoids proving it in general, but then `PairL` is stated for instances that carry a certificate.
- This is a per-instance "finite Crofton" and not a Crofton representation of ℓ: ℓ itself is not claimed to be a positive combination of |⟨u,·⟩| for a fixed D.

## 5. Conclusion

### 5.1 Availability of the three parts

1. **Cyclic hull order and projection variation: available over ℚ.** `hullPolygon`, `projection-width-twice`, `wDir-vertices`. Degenerate cases covered by `hullPolygon`. What is not connected: `wL` (G-valued, defined by `WidthMask.wList` from `hullPolygon`) is not yet rewritten as `Σ ℓ(eᵢ)/2` over `edges P` for the same polygon; `PolygonWidth`, `PolygonHullWidth.width-hull` (hull independence) are the likely links. Check before relying on it.
2. **Length structure as weighted absolute forms: partial.** Only ℚ-valued weights and ℚ-valued directional widths exist (`Weights`, `wDir`, `cab`). Missing: weights in an ordered domain M with embedding ι (here `Rad`), with `wDirM D A = Σ c_u · ι(wid u A)`, its `ListPrice`/`Pair` laws from `support-sub` times c ≥ 0, and the evaluation `cab`. The ℓ¹ and ℓ^∞ cases are the special cases D = {axes} and D = {(1,1),(1,−1)} with rational weights (fan-diminishing-identity.py); they do not need `Rad`.
3. **Calibration for Euclid: missing in general; available for T2, T6.** No rational-circle module, no `CircleIntegral` instance, no per-instance weight construction.

### 5.2 Smallest new lemma

Statement (per instance, no integral):

    euclid-pair : (C x y : List Point) (b ∈ C)
      (D : List (Point × Rad)) → NonNeg D
      → Calibrated_Rad D on edges(hull C, hull x∷C, hull y∷C, hull x∷y∷C)   -- cab D e ≡ ‖e‖
      → (wL (x ∷ y ∷ C) + wL C) ≤ (wL (x ∷ C) + wL (y ∷ C))

Proof outline: (i) generalise `wDir-vertices` and `wDir-euclid` to weights in an ordered domain with ι (copy of the ℚ proofs; same ring identities); (ii) `wL (hull) = wDirM D (hull)` from `hullPolygon` and calibration; (iii) Pair for `wDirM` from `support-sub` and c ≥ 0 (mirrors `DirectionalWidth`). Then `PairL` for Euclid is `euclid-pair` plus a certificate supplier `∀ C x y → ∃ D, calibration` (conjecture of 4.3, or a finite-search procedure with decidable positivity in `Rad`). The supplier is the only genuinely new mathematics; (i)–(iii) are generalisations of existing proofs.

### 5.3 Recommended order

1. ℓ¹ and ℓ^∞ first: they need only rational weights, `wDir`, `wDir-vertices`, and the link `wL = ½ Σ ℓ(eᵢ)` (item 5.1.1). Gives `PairL` with no `Rad` and no calibration search.
2. Generalise `Weights`/`wDir`/`cab`/`wDir-euclid` to an ordered-domain value type (5.1.2); re-derive ℓ¹/ℓ^∞ through it to show reuse.
3. Euclid: prove `euclid-pair` conditional on a calibration certificate; add a Scala or Python certificate generator (exact LP over ℚ(√·)); only then study the supplier lemma.
4. `CircleIntegral` and the rational-circle parametrization: leave for the analytic bridge (WD-bridge); not on the `PairL` path.

## 6. Aegle

Typed from `/home/piter/agda_research/aegle/tools/aegle-local`:

- `find 'Calibrated _ _ _'`: found `calibrated-2`, `calibrated-6`, `CircleIntegral` (7 matches).
- `lookup CircleIntegral`: signature of `Interface.CircleIntegral`.
- `find 'wDir _ _ ≡ _'`: `wDir-[]`, `wDir-point`, `wDir-vertices`, `wDir-hull`.
- Other lookups were by `rg` over `src` and by reading headers (the queries `Pythagor|tangent|half.angle|unit circle|rational.*circle|Farey|Stern` found nothing relevant; empty results confirmed by reading `EuclideanDirectionsInstances` and `CircleIntegral`). No Aegle query failed on a lemma that exists.

## 7. Files

- `/home/piter/agda_research/atg-r1-rational-certificates/examples/python/euclid_direction_weights.py` (script, run time a few seconds, requires numpy and scipy).
- This report.
