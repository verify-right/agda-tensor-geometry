{-# OPTIONS --safe --without-K #-}
-- Closed formulas for the seminormal norms and for the Gram determinant of the standard polytabloids.
--
-- Shape a × k; t₀, …, t_{n−1} are the standard tableaux in increasing lex order of their words, F̂ᵢ = Fᵢ / c(i, i) the monic
-- orthogonal eigenvectors of the Jucys–Murphy elements, G the Gram matrix of the standard polytabloids, and R the
-- product of the factors 1 − 1/D² of `Arithmetic.SeminormalProduct`.
--
-- Theorems, over ℚ.
--   * `swap-formula`: the squared norms ‖F̂ᵢ‖² and (a!)ᵏ · R(tᵢ) satisfy `Arithmetic.SeminormalDet.SwapFormula` for the exchanges
--     of consecutive entries that raise a tableau.  This proves, for rectangles, the hypothesis of that module.
--   * `seminormal-norm`: ‖F̂ᵢ‖² = (a!)ᵏ · R(tᵢ).
--   * `gram-determinant-product`: det G = ∏ᵢ (a!)ᵏ · R(tᵢ).
-- Proof.  By `norm-swap` the norms change by the factor 1 − 1/D² under an exchange, and so does R.  Every tableau reaches the
-- column-filled tableau by raising exchanges, and each of them increases the index.  So the column-filled
-- tableau is the last one, its eigenvector is a multiple of a polytabloid, whose squared norm is (a!)ᵏ, and there R = 1.
--
-- `SwapFormula` is instantiated here on the indices of this family of tableaux.  The hypothesis of
-- `SeminormalDet.norm≡R`, for the growth paths `SYT n ν`, needs in addition a bijection between the two models.
-- References: A. Okounkov, A. Vershik, Selecta Math. 2 (1996) 581–605, revised version https://arxiv.org/abs/math/0503040,
-- Prop. 6.1.  The ratio 1 − 1/D² of the squared norms follows from it and from orthogonality; the product is not stated there.
-- G. E. Murphy, J. Algebra 69 (1981) 287–297 (not checked against the text).
-- Setting: Chen–Yuan, arXiv:2611.28474v2 (theorem numbers not checked here).
module Arithmetic.SeminormalNorm where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _∸_; _^_; _!)
import Data.Nat.Properties as NP
open import Data.Fin.Base using (Fin; zero; suc; toℕ; _<_; _>_)
open import Data.Fin.Properties using (<-cmp)
open import Data.Fin.Induction using (>-wellFounded)
open import Data.List.Base as List using (List)
open import Data.List.Relation.Unary.Any using (Any)
open import Data.List.Relation.Unary.AllPairs using (AllPairs)
open import Data.Vec.Base using (lookup)
open import Data.Vec.Properties using (lookup∘tabulate)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥-elim)
open import Data.Integer.Base as ZB using (ℤ; +_)
import Data.Integer.Properties as Z
open import Data.Integer.Solver using (module +-*-Solver)
open import Data.Rational.Base using (ℚ; 1ℚ; _*_; _-_)
import Data.Rational.Properties as Q
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Induction.WellFounded using (Acc; acc)
open import Relation.Nullary using (¬_)
open import Relation.Binary.Definitions using (Tri; tri<; tri≈; tri>)
open import Relation.Binary.Construct.Closure.Equivalence using (EqClosure)
open import Relation.Binary.Construct.Closure.ReflexiveTransitive using (ε; _◅_; _◅◅_)
open import Relation.Binary.Construct.Closure.Symmetric using (bwd)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst; subst₂)
open import Algebra.Bundles using (CommutativeRing)

private module ZR = CommutativeRing Z.+-*-commutativeRing

open import Algebra.FinSumSupport ZR.+-monoid using (sum-single)
open import Matrix.Determinant Z.+-*-commutativeRing using (det)
open import Matrix.Determinant.Triangular Z.+-*-commutativeRing using (prod)
open import Algebra.RationalAMGM using (qprod)
open import Arithmetic.IntegerRational using (ι; +-homo; *-homo)
open import Tensor.WordBasis using (Word; Perm; inner)
open import Tensor.SpechtColumns using (size; ffprod; norm-tableau-vector)
open import Tensor.DeterminantTensor using (ff; ff-factorial)
open import Tensor.InvariantReconstruct using (rho-cong)
open import Arithmetic.AdjacentSwap using (swap; swap-x; swap-y; swap-other)
open import Arithmetic.SpechtVector using (rect; box; rowword; lookup-rowword; rho; box-surjective)
open import Arithmetic.SpechtStandard using (StdTab; tab; _≈π_)
open import Arithmetic.SpechtLeading using (rank; lex-first; <ˡ⇒rank<)
import Arithmetic.SpechtStandardSort as Sort
open import Arithmetic.SpechtStandardBasis using (module Basis)
open import Arithmetic.JucysMurphyMatrix using (content)
open import Arithmetic.JucysMurphyEigenvector using (inner-cong; inner-comm)
open import Arithmetic.JucysMurphyEigenbasis using (module Eigenbasis)
open import Arithmetic.SeminormalGram using (module Gram)
open import Arithmetic.SeminormalSwap using (inner-scale; module NormSwap)
open import Arithmetic.SeminormalProduct
open import Arithmetic.SeminormalDet using (SwapFormula; norm≡R-along)

------------------------------------------------------------------------
-- Words and contents in terms of boxes

module _ {a k : ℕ} where
  private d = size (rect a k)

  -- The content of the entry of the box (c, r) is c − r.
  content-box : ∀ (t : Perm d) {μ} c r → Perm.π t (box {a} {k} c r) ≡ μ → content {a} {k} t μ ≡ + toℕ c ZB.- + toℕ r
  content-box t c r e = trans (cong (λ b → + toℕ (col {a} {k} b) ZB.- + toℕ (row {a} {k} b)) (trans (cong (Perm.π⁻¹ t) (sym e)) (Perm.π⁻¹π t (box c r))))
    (cong₂ (λ i j → + toℕ i ZB.- + toℕ j) (col-box {a} {k} c r) (row-box {a} {k} c r))

  -- The letter of the word at the entry of the box (c, r) is r.
  word-box : ∀ (t : Perm d) {μ} c r → Perm.π t (box {a} {k} c r) ≡ μ → lookup (rho a k t) μ ≡ r
  word-box t {μ} c r e = trans (lookup∘tabulate (λ i → lookup (rowword a k) (Perm.π⁻¹ t i)) μ)
    (trans (cong (lookup (rowword a k)) (trans (cong (Perm.π⁻¹ t) (sym e)) (Perm.π⁻¹π t (box c r)))) (lookup-rowword {a} {k} c r))

  -- A raising exchange increases the word.
  raising-rank : ∀ {t t′ : StdTab a k} → Raising t t′ → rank (rho a k (tab t)) ℕ.< rank (rho a k (tab t′))
  raising-rank {t} {t′} E = <ˡ⇒rank< (lex-first (rho a k (tab t)) (rho a k (tab t′)) x before
      (subst₂ _<_ (sym (word-box (tab t) c r at-x)) (sym (word-box (tab t′) e s (trans (entries (box e s)) (trans (cong (swap x y) at-y) (swap-y next))))) above))
    where
    open Raising E
    before : ∀ q → q < x → lookup (rho a k (tab t)) q ≡ lookup (rho a k (tab t′)) q
    before q q<x = go (box-surjective {a} k (Perm.π⁻¹ (tab t) q))
      where
      go : (Σ (Fin k) λ c′ → Σ (Fin a) λ r′ → box {a} {k} c′ r′ ≡ Perm.π⁻¹ (tab t) q) → lookup (rho a k (tab t)) q ≡ lookup (rho a k (tab t′)) q
      go (c′ , r′ , eq) = trans (word-box (tab t) c′ r′ at) (sym (word-box (tab t′) c′ r′ (trans (entries (box c′ r′)) (trans (cong (swap x y) at)
          (swap-other next (λ q≡x → NP.<-irrefl (cong toℕ q≡x) q<x)
            (λ q≡y → NP.<-asym q<x (subst (toℕ x ℕ.<_) (sym (trans (cong toℕ q≡y) next)) (NP.n<1+n (toℕ x)))))))))
        where
        at : Perm.π (tab t) (box c′ r′) ≡ q
        at = trans (cong (Perm.π (tab t)) eq) (Perm.ππ⁻¹ (tab t) q)

  Raising-cong : ∀ {t t′ t″ : StdTab a k} → t′ ≈π t″ → Raising t t′ → Raising t t″
  Raising-cong h E = record { x = x ; y = y ; next = next ; c = c ; e = e ; r = r ; s = s ; right = right ; above = above
    ; at-x = at-x ; at-y = at-y ; entries = λ b → trans (sym (h b)) (entries b) }
    where open Raising E

-- The gap is the difference of the contents c − r and e − s.
gap-difference : ∀ {c e r s} → e ℕ.≤ c → r ℕ.≤ s → (+ c ZB.- + r) ZB.- (+ e ZB.- + s) ≡ + ((c ∸ e) ℕ.+ (s ∸ r))
gap-difference {c} {e} {r} {s} e≤c r≤s = trans (cong₂ (λ m n → (m ZB.- + r) ZB.- (+ e ZB.- n)) (split e≤c) (split r≤s))
  (trans (solve 4 (λ e r u v → ((e :+ u) :- r) :- (e :- (r :+ v)) := u :+ v) refl (+ e) (+ r) (+ (c ∸ e)) (+ (s ∸ r))) (sym (Z.pos-+ (c ∸ e) (s ∸ r))))
  where
  open +-*-Solver
  split : ∀ {m n} → m ℕ.≤ n → + n ≡ + m ZB.+ + (n ∸ m)
  split {m} {n} h = trans (cong +_ (sym (NP.m+[n∸m]≡n h))) (Z.pos-+ m (n ∸ m))

-- ⟨b, b⟩ = (a!)ᵏ for a polytabloid b.
ffprod-rect : ∀ a k → ffprod a (rect a k) ≡ + ((a !) ^ k)
ffprod-rect a zero = refl
ffprod-rect a (suc k) = trans (cong₂ ZB._*_ full (ffprod-rect a k)) (sym (Z.pos-* (a !) ((a !) ^ k)))
  where
  full : ff a a ≡ + (a !)
  full = trans (sym (Z.*-identityʳ (ff a a))) (trans (cong (λ n → ff a a ZB.* + (n !)) (sym (NP.n∸n≡0 a))) (ff-factorial a a NP.≤-refl))

-- (D² − 1) M C = D² N E  ⇒  N / C = (1 − 1/D²) · (M / E)
private
  ratio : ∀ D i N M C C′ E E′ → D * i ≡ 1ℚ → C * C′ ≡ 1ℚ → E * E′ ≡ 1ℚ → (D * D - 1ℚ) * M * C ≡ D * D * N * E →
    N * C′ ≡ (1ℚ - i * i) * (M * E′)
  ratio D i N M C C′ E E′ hD hC hE h =
    trans (sym (units (N * C′)))
      (trans (cong₂ (λ u v → (N * C′) * (u * u) * v) (sym hD) (sym hE))
        (trans (gather D i N C′ E E′)
          (trans (cong (λ z → i * i * C′ * E′ * z) (sym h))
            (trans (spread D i M C C′ E′)
              (trans (cong₂ (λ u v → (u * u - i * i) * (v * (M * E′))) hD hC) (finish i (M * E′)))))))
    where
    units : ∀ z → z * (1ℚ * 1ℚ) * 1ℚ ≡ z
    units = solve-∀
    gather : ∀ D i N C′ E E′ → (N * C′) * ((D * i) * (D * i)) * (E * E′) ≡ i * i * C′ * E′ * (D * D * N * E)
    gather = solve-∀
    spread : ∀ D i M C C′ E′ → i * i * C′ * E′ * ((D * D - 1ℚ) * M * C) ≡ ((D * i) * (D * i) - i * i) * ((C * C′) * (M * E′))
    spread = solve-∀
    finish : ∀ i z → (1ℚ * 1ℚ - i * i) * (1ℚ * z) ≡ (1ℚ - i * i) * z
    finish = solve-∀

ι-prod : ∀ {n} (f : Fin n → ℤ) → ι (prod f) ≡ qprod (λ i → ι (f i))
ι-prod {zero} f = refl
ι-prod {suc n} f = trans (*-homo (f zero) (prod (λ i → f (suc i)))) (cong (ι (f zero) *_) (ι-prod (λ i → f (suc i))))

module SeminormalNorms (a k : ℕ) (ts : List (StdTab a k)) (nodup : AllPairs (λ s t → ¬ s ≈π t) ts)
  (complete : ∀ s → Any (s ≈π_) ts) where

  open Basis a k ts nodup complete using (sorted; family; b; position) renaming (m to n)
  open Eigenbasis a k ts nodup complete using (coefficients; F; F-leading; F-nonzero)
  open Gram a k ts nodup complete using (G; norm; gram-determinant)
  private module S = NormSwap a k ts nodup complete
  open S using (c; Exchanged; norm-swap)

  standard : Fin n → StdTab a k
  standard = List.lookup sorted

  private
    square : Fin n → ℤ
    square i = c i ZB.* c i

    square-nonzero : ∀ i → ¬ square i ≡ + 0
    square-nonzero i e = go (Z.i*j≡0⇒i≡0∨j≡0 (c i) e)
      where
      go : c i ≡ + 0 ⊎ c i ≡ + 0 → _
      go (inj₁ z) = proj₂ (F-leading i) z
      go (inj₂ z) = proj₂ (F-leading i) z

    inverse : Fin n → ℚ
    inverse i = reciprocal (square i) (square-nonzero i)

    square-inverse : ∀ i → ι (square i) * inverse i ≡ 1ℚ
    square-inverse i = *-reciprocal (square i) (square-nonzero i)

  -- ‖F̂ᵢ‖² = ⟨Fᵢ, Fᵢ⟩ / c(i, i)²
  monic-norm : Fin n → ℚ
  monic-norm i = ι (norm i) * inverse i

  ----------------------------------------------------------------------
  -- Raising exchanges on indices

  _~_ : Fin n → Fin n → Set
  i ~ j = Raising (standard i) (standard j)

  same-index : ∀ i j → standard i ≈π standard j → i ≡ j
  same-index i j h = Sort.family-ρ-injective a k ts nodup i j (rho-cong (standard i) (standard j) h)

  raising-< : ∀ {i j} → i ~ j → i < j
  raising-< {i} {j} E = go (<-cmp i j)
    where
    up : rank (rho a k (family i)) ℕ.< rank (rho a k (family j))
    up = raising-rank E
    go : Tri (i < j) (i ≡ j) (j < i) → i < j
    go (tri< lt _ _) = lt
    go (tri≈ _ e _) = ⊥-elim (NP.<-irrefl (cong (λ l → rank (rho a k (family l))) e) up)
    go (tri> _ _ gt) = ⊥-elim (NP.<-asym up (<ˡ⇒rank< (Sort.family-sorted a k ts nodup j i gt)))

  norm-raising : ∀ {i j} (E : i ~ j) → monic-norm i ≡ weight (Raising.gap E) * monic-norm j
  norm-raising {i} {j} E = ratio (ι (+ gap)) (recip gap) (ι (norm i)) (ι (norm j)) (ι (square i)) (inverse i) (ι (square j)) (inverse j)
      (gap-recip gap (NP.≤-trans (ℕ.s≤s ℕ.z≤n) (two≤ {a} {k} right above))) (square-inverse i) (square-inverse j) equation
    where
    open Raising E
    X : Exchanged i j
    X = record { x = x ; y = y ; next = next ; entries = entries }
    Δ = S.axial (raising-< E) X
    gap-recip : ∀ m → 1 ℕ.≤ m → ι (+ m) * recip m ≡ 1ℚ
    gap-recip (suc m) _ = ν-recip m
    Δ-gap : Δ ≡ + gap
    Δ-gap = trans (cong₂ ZB._-_ (content-box (family j) (Raising.c E) r (trans (entries (box (Raising.c E) r)) (trans (cong (swap x y) at-x) (swap-x next))))
        (content-box (family j) e s (trans (entries (box e s)) (trans (cong (swap x y) at-y) (swap-y next)))))
      (gap-difference (NP.<⇒≤ right) (NP.<⇒≤ above))
    integral : (+ gap ZB.* + gap ZB.- + 1) ZB.* norm j ZB.* square i ≡ + gap ZB.* + gap ZB.* norm i ZB.* square j
    integral = subst (λ D → (D ZB.* D ZB.- + 1) ZB.* norm j ZB.* square i ≡ D ZB.* D ZB.* norm i ZB.* square j) Δ-gap (norm-swap (raising-< E) X)
    g = + gap
    equation : (ι g * ι g - 1ℚ) * ι (norm j) * ι (square i) ≡ ι g * ι g * ι (norm i) * ι (square j)
    equation = trans (sym left) (trans (cong ι integral) right′)
      where
      left : ι ((g ZB.* g ZB.- + 1) ZB.* norm j ZB.* square i) ≡ (ι g * ι g - 1ℚ) * ι (norm j) * ι (square i)
      left = trans (*-homo ((g ZB.* g ZB.- + 1) ZB.* norm j) (square i)) (cong (_* ι (square i))
        (trans (*-homo (g ZB.* g ZB.- + 1) (norm j)) (cong (_* ι (norm j)) (trans (+-homo (g ZB.* g) (ZB.- (+ 1))) (cong (_- 1ℚ) (*-homo g g))))))
      right′ : ι (g ZB.* g ZB.* norm i ZB.* square j) ≡ ι g * ι g * ι (norm i) * ι (square j)
      right′ = trans (*-homo (g ZB.* g ZB.* norm i) (square j)) (cong (_* ι (square j))
        (trans (*-homo (g ZB.* g) (norm i)) (cong (_* ι (norm i)) (*-homo g g))))

  ----------------------------------------------------------------------
  -- The last tableau is column-filled

  last : Fin n
  last = proj₁ (position (column-filled a k))

  last-column-filled : standard last ≈π column-filled a k
  last-column-filled q = sym (proj₂ (position (column-filled a k)) q)

  private
    climb : ∀ i → Acc _>_ i → EqClosure _~_ last i × toℕ i ℕ.≤ toℕ last
    climb i (acc rs) = go (raise (standard i))
      where
      go : standard i ≈π column-filled a k ⊎ Σ (StdTab a k) (Raising (standard i)) → EqClosure _~_ last i × toℕ i ℕ.≤ toℕ last
      go (inj₁ same) = subst (λ j → EqClosure _~_ last j × toℕ j ℕ.≤ toℕ last)
        (same-index last i (λ q → trans (last-column-filled q) (sym (same q)))) (ε , NP.≤-refl)
      go (inj₂ (t′ , E)) = proj₁ rest ◅◅ (bwd up ◅ ε) , NP.≤-trans (NP.<⇒≤ (raising-< up)) (proj₂ rest)
        where
        j = proj₁ (position t′)
        up : i ~ j
        up = Raising-cong (proj₂ (position t′)) E
        rest = climb j (rs (raising-< up))

  connected : ∀ i → EqClosure _~_ last i
  connected i = proj₁ (climb i (>-wellFounded i))

  last-maximal : ∀ i → toℕ i ℕ.≤ toℕ last
  last-maximal i = proj₂ (climb i (>-wellFounded i))

  private
    T = Word a (size (rect a k)) → ℤ

    unit : ℤ
    unit = + ((a !) ^ k)

    F-last : ∀ w → F last w ≡ c last ZB.* b last w
    F-last w = sum-single {n} (λ s → coefficients last s ZB.* b s w) last (λ s ne → off s ne (<-cmp s last))
      where
      off : ∀ s → ¬ s ≡ last → Tri (s < last) (s ≡ last) (last < s) → coefficients last s ZB.* b s w ≡ + 0
      off s ne (tri< lt _ _) = trans (cong (ZB._* b s w) (proj₁ (F-leading last) s lt)) (Z.*-zeroˡ (b s w))
      off s ne (tri≈ _ e _) = ⊥-elim (ne e)
      off s ne (tri> _ _ gt) = ⊥-elim (NP.<⇒≱ gt (last-maximal s))

    norm-last : norm last ≡ square last ZB.* unit
    norm-last = trans (inner-cong {y = F last} F-last (λ _ → refl))
      (trans (inner-scale (c last) (b last) (F last))
        (trans (cong (c last ZB.*_) (trans (inner-comm (b last) (F last)) (trans (inner-cong {y = b last} F-last (λ _ → refl)) (inner-scale (c last) (b last) (b last)))))
          (trans (sym (Z.*-assoc (c last) (c last) (inner (b last) (b last))))
            (cong (square last ZB.*_) (trans (norm-tableau-vector a (rect a k) (family last)) (ffprod-rect a k))))))

    unit-nonzero : ¬ unit ≡ + 0
    unit-nonzero e = F-nonzero last (trans norm-last (trans (cong (square last ZB.*_) e) (Z.*-zeroʳ (square last))))

    monic-norm-last : monic-norm last ≡ ι unit
    monic-norm-last = trans (cong (λ z → ι z * inverse last) norm-last) (trans (cong (_* inverse last) (*-homo (square last) unit))
      (trans (rearrange (ι (square last)) (ι unit) (inverse last)) (trans (cong (_* ι unit) (square-inverse last)) (Q.*-identityˡ (ι unit)))))
      where
      rearrange : ∀ p u q → (p * u) * q ≡ (p * q) * u
      rearrange = solve-∀

  ----------------------------------------------------------------------
  -- The theorems

  formula : Fin n → ℚ
  formula i = ι (+ ((a !) ^ k)) * R (standard i)

  swap-formula : SwapFormula _~_ monic-norm formula
  swap-formula = record
    { R⁻¹ = λ i → reciprocal unit unit-nonzero * R⁻¹ (standard i)
    ; R⁻¹-R = λ i → trans (regroup (reciprocal unit unit-nonzero) (R⁻¹ (standard i)) (ι unit) (R (standard i)))
        (cong₂ _*_ (*-reciprocal unit unit-nonzero) (R⁻¹-R (standard i)))
    ; cross = λ {i} {j} E → trans (cong (λ z → monic-norm j * (ι unit * z)) (R-raising E))
        (trans (move (monic-norm j) (ι unit) (weight (Raising.gap E)) (R (standard j))) (cong (_* formula j) (sym (norm-raising E))))
    }
    where
    regroup : ∀ u′ r′ u r → (u′ * r′) * (u * r) ≡ (u * u′) * (r′ * r)
    regroup = solve-∀
    move : ∀ m u w r → m * (u * (w * r)) ≡ (w * m) * (u * r)
    move = solve-∀

  seminormal-norm : ∀ i → monic-norm i ≡ formula i
  seminormal-norm i = norm≡R-along swap-formula (connected i)
    (trans monic-norm-last (sym (trans (cong (ι unit *_) (R-column-filled (standard last) last-column-filled)) (Q.*-identityʳ (ι unit)))))

  gram-determinant-product : ι (det G) ≡ qprod formula
  gram-determinant-product = trans (sym (Q.*-identityˡ (ι (det G))))
    (trans (cong (_* ι (det G)) (sym cancelled))
      (trans (pull (qprod (λ i → ι (square i))) (qprod inverse) (ι (det G)))
        (trans (cong (_* qprod inverse) scaled)
          (trans (qprod-* (λ i → ι (norm i)) inverse) (qprod-cong seminormal-norm)))))
    where
    cancelled : qprod (λ i → ι (square i)) * qprod inverse ≡ 1ℚ
    cancelled = trans (qprod-* (λ i → ι (square i)) inverse) (qprod-ones square-inverse)
    pull : ∀ p q z → (p * q) * z ≡ (p * z) * q
    pull = solve-∀
    scaled : qprod (λ i → ι (square i)) * ι (det G) ≡ qprod (λ i → ι (norm i))
    scaled = trans (cong (_* ι (det G)) (sym (ι-prod square))) (trans (sym (*-homo (prod square) (det G)))
      (trans (cong ι gram-determinant) (ι-prod norm)))
