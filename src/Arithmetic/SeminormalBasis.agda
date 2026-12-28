{-# OPTIONS --safe --without-K #-}

-- The seminormal vectors form a basis of the rational Specht module.
--
-- Fix a partition shape.  Let t_0, …, t_{N−1} be its standard tableaux (`tableauAt`) and v_i = v_{t_i} their seminormal
-- vectors, as functions on tabloids (`basis`).  Results:
--   * `basis-independent`: Σ_i q_i v_i = 0 implies q = 0;
--   * `basis-spanned`: every function in the span of the seminormal vectors is a combination of the v_i;
--   * `polytabloid-combination-spanned`: this includes every rational combination of polytabloids e_t;
--   * `seminormalCoordinates`, `seminormalCoordinates-value`, `seminormalCoordinates-unique`: such a function f is
--     Σ_i q_i v_i for exactly one q.
-- `index` finds the place of a standard tableau in the list.  Tableaux are compared by the cells of their
-- entries.
--
-- Independence holds because the v_i are joint eigenvectors of the Jucys-Murphy elements, their eigenvalues are
-- the contents, and standard tableaux with equal contents are equal.
--
-- References: A. Okounkov, A. Vershik, A new approach to representation theory of symmetric groups,
-- Selecta Math. 2 (1996), 581-605, revised version https://arxiv.org/abs/math/0503040, Prop. 5.3 and §6;
-- G. E. Murphy, A new construction of Young's seminormal representation of the symmetric groups,
-- J. Algebra 69 (1981), 287-297 (not checked against the text).

module Arithmetic.SeminormalBasis where

open import Data.Fin.Base using (Fin)
open import Data.Integer.Base as ℤ using (ℤ; +_)
open import Data.List.Base using ([]; _∷_)
open import Data.Nat.Base using (ℕ) renaming (_<_ to _<ℕ_)
import Data.Nat.Properties as ℕP
open import Data.Product.Base using (∃; _,_; proj₁; proj₂)
open import Data.Rational.Base as ℚ using (ℚ; 0ℚ; 1ℚ)
import Data.Rational.Properties as QP
open import Data.Vec.Base using (lookup)
open import Function.Base using (_∘_)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; sym; trans; cong)

open import Arithmetic.ColumnReadOrder using (Shape; size; cell; module Tableaux)
open import Arithmetic.FunctionBasis
  using (Independent; combine; coordinates; coordinates-value; coordinates-unique)
open import Arithmetic.GarnirWiring using (colLen)
open import Arithmetic.IntegerRational using (ι; injective)
open import Arithmetic.JointEigenvectorIndependence using (eigenvectors-independent)
open import Arithmetic.JointEigenvectorProjection
  using (Linear; Spanned; spanned-cong; spanned-0; spanned-term; spanned-+; spanned-*; linearCombination)
open import Arithmetic.PolytabloidContentTriangular using (tabloidOf; contentOf)
open import Arithmetic.RowDescent using (Partition; colLen-mono; cell-bound)
open import Arithmetic.SeminormalSpan
  using (StandardCT; seminormal; seminormal-contents; monic-extensional; monic-leading; polytabloid-spanned)
open import Arithmetic.SeminormalVector using
  (rationalJucysMurphy; rationalJucysMurphy-cong; rationalJucysMurphy-+; rationalJucysMurphy-*;
   rationalCombination; monic; Seminormal; seminormal-vector)
open import Arithmetic.StandardContentInjective using (contentOf-injective; contentOf-separates)
open import Arithmetic.StandardTableauEnumeration
  using (count; standardAt; standardAt-standard; standardAt-injective; standardAt-complete)
open import Arithmetic.TableauBlocks using (cell-inj)
import Arithmetic.TableauPosBridge as TPB
open import Arithmetic.TabloidDominance using (Tabloid)
open import Arithmetic.YoungSeminormalForm using (cellOf)

private
  1≢0 : 1ℚ ≢ 0ℚ
  1≢0 ()

-- the Jucys-Murphy elements are linear
jucysMurphy-linear : ∀ {ℓ n} (m : Fin n) → Linear {Tabloid ℓ n} (rationalJucysMurphy m)
jucysMurphy-linear m = record
  { cong-≗ = rationalJucysMurphy-cong m ; add = rationalJucysMurphy-+ m ; mul = rationalJucysMurphy-* m }

module _ (cs : Shape) (P : Partition cs) where
  open Tableaux (cell cs)

  private
    n = size cs
    ℓ = colLen cs 0

    rowBound : ∀ i → proj₂ (cell cs i) <ℕ ℓ
    rowBound i = ℕP.<-≤-trans (cell-bound cs i) (colLen-mono cs P 0 (proj₁ (cell cs i)))

  -- the number of standard tableaux
  dimension : ℕ
  dimension = count (cell cs)

  tableauAt : Fin dimension → StandardCT cs P
  tableauAt i = (standardAt (cell cs) i , proj₁ (standardAt-standard (cell cs) i)) , standardAt-standard (cell cs) i

  cellAt : Fin dimension → Fin n → Fin n
  cellAt i = cellOf cs P (proj₁ (tableauAt i))

  contentAt : Fin dimension → Fin n → ℤ
  contentAt i = contentOf cs P (proj₁ (tableauAt i))

  basis : Fin dimension → Tabloid ℓ n → ℚ
  basis i = seminormal cs P (tableauAt i)

  basis-eigen : ∀ i m r → rationalJucysMurphy m (basis i) r ≡ ι (contentAt i m) ℚ.* basis i r
  basis-eigen i = proj₂ (proj₂ (seminormal-vector cs P (proj₁ (tableauAt i)) (proj₂ (tableauAt i))))

  basis-extensional : ∀ i {r s : Tabloid ℓ n} → (∀ x → r x ≡ s x) → basis i r ≡ basis i s
  basis-extensional i = monic-extensional cs P (proj₁ (tableauAt i))
    (proj₁ (seminormal-vector cs P (proj₁ (tableauAt i)) (proj₂ (tableauAt i))))

  basis-leading : ∀ i → basis i (tabloidOf cs P (proj₁ (tableauAt i))) ≡ 1ℚ
  basis-leading i = monic-leading cs P (proj₁ (tableauAt i))
    (proj₁ (seminormal-vector cs P (proj₁ (tableauAt i)) (proj₂ (tableauAt i))))
    (proj₁ (proj₂ (seminormal-vector cs P (proj₁ (tableauAt i)) (proj₂ (tableauAt i)))))

  content-separated : ∀ i j → i ≢ j → ∃ λ m → contentAt i m ≢ contentAt j m
  content-separated i j ne = contentOf-separates cs P (proj₁ (tableauAt i)) (proj₁ (tableauAt j))
    (proj₂ (tableauAt i)) (proj₂ (tableauAt j)) (ne ∘ standardAt-injective (cell cs) i j)

  cells-injective : ∀ i j → (∀ x → cellAt i x ≡ cellAt j x) → i ≡ j
  cells-injective i j same = standardAt-injective (cell cs) i j
    (contentOf-injective cs P (proj₁ (tableauAt i)) (proj₁ (tableauAt j)) (proj₂ (tableauAt i)) (proj₂ (tableauAt j))
      (λ m → cong (λ k → + col k ℤ.- + row k) (same m)))

  basis-independent : Independent basis
  basis-independent = eigenvectors-independent rationalJucysMurphy jucysMurphy-linear basis
    (λ i m → ι (contentAt i m)) basis-eigen separated
    (λ i → tabloidOf cs P (proj₁ (tableauAt i)) , λ z → 1≢0 (trans (sym (basis-leading i)) z))
    where
    separated : ∀ i j → i ≢ j → ∃ λ m → ι (contentAt i m) ≢ ι (contentAt j m)
    separated i j ne = lift (content-separated i j ne)
      where
      lift : (∃ λ m → contentAt i m ≢ contentAt j m) → ∃ λ m → ι (contentAt i m) ≢ ι (contentAt j m)
      lift (m , ne′) = m , ne′ ∘ injective

  ----------------------------------------------------------------------
  -- Every standard tableau is in the list

  index : StandardCT cs P → Fin dimension
  index (t , st) = proj₁ (standardAt-complete (cell cs) (proj₁ t) st)

  index-cell : ∀ t x → cellAt (index t) x ≡ cellOf cs P (proj₁ t) x
  index-cell (t , st) x = TPB.at-unique (cell cs) rowBound (cell-inj cs) (standardAt (cell cs) (index (t , st)))
    (cellOf cs P t x) x
    (trans (cong (λ w → lookup w (cellOf cs P t x)) (proj₂ (standardAt-complete (cell cs) (proj₁ t) st)))
      (TPB.at-entry (cell cs) rowBound (cell-inj cs) (proj₁ t) x))

  private
    -- standard tableaux with the same cells have the same seminormal vector; s is a variable here, so that
    -- `standardAt` is not evaluated
    seminormal-cells : ∀ (s t : StandardCT cs P) → (∀ m → cellOf cs P (proj₁ s) m ≡ cellOf cs P (proj₁ t) m) →
      ∀ l → Seminormal cs P (proj₁ t) l → ∀ r → seminormal cs P s r ≡ monic cs P (proj₁ t) l r
    seminormal-cells (s , ss) (t , st) same l sem = seminormal-contents cs P s t ss st
      (λ m → cong (λ k → + col k ℤ.- + row k) (same m))
      (proj₁ (seminormal-vector cs P s ss)) l (proj₂ (seminormal-vector cs P s ss)) sem

  index-value : ∀ t l → Seminormal cs P (proj₁ t) l → ∀ r → basis (index t) r ≡ monic cs P (proj₁ t) l r
  index-value t = seminormal-cells (tableauAt (index t)) t (index-cell t)

  ----------------------------------------------------------------------
  -- Coordinates

  basis-spanned : ∀ {f : Tabloid ℓ n → ℚ} → Spanned (seminormal cs P) f → Spanned basis f
  basis-spanned (l , h) = spanned-cong basis h (terms l)
    where
    terms : ∀ l → Spanned basis (linearCombination (seminormal cs P) l)
    terms []            = spanned-0 basis
    terms ((q , t) ∷ l) = spanned-+ basis
      (spanned-* basis q (spanned-cong basis
        (λ r → sym (index-value t (proj₁ (seminormal-vector cs P (proj₁ t) (proj₂ t)))
          (proj₂ (seminormal-vector cs P (proj₁ t) (proj₂ t))) r))
        (spanned-term basis (index t))))
      (terms l)

  polytabloid-combination-spanned : ∀ l → Spanned (seminormal cs P) (rationalCombination cs P l)
  polytabloid-combination-spanned []            = spanned-0 (seminormal cs P)
  polytabloid-combination-spanned ((q , t) ∷ l) = spanned-+ (seminormal cs P)
    (spanned-* (seminormal cs P) q (polytabloid-spanned cs P t)) (polytabloid-combination-spanned l)

  seminormalCoordinates : ∀ {f : Tabloid ℓ n → ℚ} → Spanned (seminormal cs P) f → Fin dimension → ℚ
  seminormalCoordinates h = coordinates basis (basis-spanned h)

  seminormalCoordinates-value : ∀ {f : Tabloid ℓ n → ℚ} (h : Spanned (seminormal cs P) f) r →
    f r ≡ combine basis (seminormalCoordinates h) r
  seminormalCoordinates-value h = coordinates-value basis (basis-spanned h)

  seminormalCoordinates-unique : ∀ {f : Tabloid ℓ n → ℚ} (h : Spanned (seminormal cs P) f) q →
    (∀ r → f r ≡ combine basis q r) → ∀ i → q i ≡ seminormalCoordinates h i
  seminormalCoordinates-unique h = coordinates-unique basis basis-independent (basis-spanned h)
