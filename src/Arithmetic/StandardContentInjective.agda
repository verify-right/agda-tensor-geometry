{-# OPTIONS --safe --without-K #-}

-- A standard tableau is determined by the contents of its entries.
--
-- The content of an entry x of a tableau t is c_x(t) = column − row of the cell of x.
-- Theorem (`content-injective`).  Let s and t be standard tableaux of one shape.  If
-- c_x(s) = c_x(t) for every entry x, then s and t have the same word.
--
-- Proof.  Induction on x: assume that every y < x has the same cell in s and in t.  Let x lie in
-- the cell (c, r) of s and in (c′, r′) of t, so c − r = c′ − r′.  If r < r′ then c < c′, and the
-- cells (c, r) and (c′, r) belong to the shape.  The entry y of t in (c, r) satisfies
-- y = t(c, r) < t(c′, r) < t(c′, r′) = x, so by induction y lies in the cell (c, r) of s, which
-- holds x: a contradiction.  The case r′ < r is symmetric, and r = r′ gives c = c′.
--
-- The shape is any list of column lengths.  `contentOf-injective` is the statement for
-- the content of `Arithmetic.PolytabloidContentTriangular`, and `content-separates` finds an entry
-- with different contents when the words differ.
--
-- Arithmetic.ContentSeparation proves the theorem for rectangular shapes.
-- Reference: A. Okounkov, A. Vershik, A new approach to representation theory of symmetric
-- groups, Selecta Math. 2 (1996), 581-605, §§5-6.

module Arithmetic.StandardContentInjective where

open import Data.Empty using (⊥-elim)
open import Data.Fin.Base using (Fin)
import Data.Fin.Base as Fin
open import Data.Fin.Induction using (<-wellFounded)
import Data.Fin.Properties as FinP
open import Data.Integer.Base as ℤ using (ℤ; +_)
import Data.Integer.Properties as ZP
open import Data.Nat.Base using (ℕ; _+_; _<_)
import Data.Nat.Properties as ℕP
open import Data.Product.Base using (∃; _,_; proj₁; proj₂)
import Data.Vec.Properties as VecP
open import Induction.WellFounded using (Acc; acc)
open import Relation.Binary.Definitions using (Tri; tri<; tri≈; tri>)
open import Relation.Binary.PropositionalEquality
  using (_≡_; _≢_; refl; sym; trans; cong; cong₂; subst; subst₂)
open import Relation.Nullary using (¬_)

open import Arithmetic.ColumnReadOrder using (Shape; size; cell; module Tableaux)
open import Arithmetic.ContentSeparation using (difference)
open import Arithmetic.GarnirWiring using (colLen)
open import Arithmetic.PolytabloidContentTriangular using (contentOf)
open import Arithmetic.RowDescent using (Partition; colLen-mono; cell-bound; cellAt; cell-cellAt)
open import Arithmetic.TableauBlocks using (cell-inj)
import Arithmetic.TableauPosBridge as TPB

module _ (cs : Shape) {ℓ : ℕ} (rowBound : ∀ i → proj₂ (cell cs i) < ℓ) where
  open Tableaux (cell cs)

  private
    n = size cs

    at : Tableau → Fin n → Fin n
    at = TPB.at (cell cs) rowBound (cell-inj cs)

    at-entry : ∀ t x → entry t (at t x) ≡ x
    at-entry = TPB.at-entry (cell cs) rowBound (cell-inj cs)

    at-unique : ∀ t i x → entry t i ≡ x → at t x ≡ i
    at-unique = TPB.at-unique (cell cs) rowBound (cell-inj cs)

  -- column − row of the cell of x
  cellContent : Tableau → Fin n → ℤ
  cellContent t x = + col (at t x) ℤ.- + row (at t x)

  private
    -- entries increase from a cell to every cell strictly below and to the right
    south-east : ∀ t → Standard t → ∀ i j → row i < row j → col i < col j → entry t i Fin.< entry t j
    south-east t (columns , rows) i j r<r′ c<c′ = FinP.<-trans
      (rows i k (sym row-k) (subst (col i <_) (sym col-k) c<c′))
      (columns k j col-k (subst (_< row j) (sym row-k) r<r′))
      where
      inside : row i < colLen cs (col j)
      inside = ℕP.<-trans r<r′ (cell-bound cs j)
      k : Fin n
      k = cellAt cs (col j) (row i) inside
      col-k : col k ≡ col j
      col-k = cong proj₁ (cell-cellAt cs (col j) (row i) inside)
      row-k : row k ≡ row i
      row-k = cong proj₂ (cell-cellAt cs (col j) (row i) inside)

    -- if the smaller entries agree, x is not strictly further down and to the right in t
    no-shift : ∀ s t → Standard t → ∀ x → (∀ y → y Fin.< x → at s y ≡ at t y) →
      row (at s x) < row (at t x) → ¬ col (at s x) < col (at t x)
    no-shift s t st x ih r<r′ c<c′ = FinP.<-irrefl y≡x y<x
      where
      y : Fin n
      y = entry t (at s x)
      y<x : y Fin.< x
      y<x = subst (y Fin.<_) (at-entry t x) (south-east t st (at s x) (at t x) r<r′ c<c′)
      y≡x : y ≡ x
      y≡x = trans (sym (at-entry s y))
        (trans (cong (entry s) (trans (ih y y<x) (at-unique t (at s x) y refl))) (at-entry s x))

    -- with equal contents, a lower row means a later column
    right-of : ∀ {c r c′ r′} → c + r′ ≡ c′ + r → r < r′ → c < c′
    right-of {c} {r} {c′} e r<r′ = ℕP.+-cancelʳ-< r c c′ (subst (c + r <_) e (ℕP.+-monoʳ-< c r<r′))

    module _ (s t : Tableau) (ss : Standard s) (st : Standard t)
             (same : ∀ x → cellContent s x ≡ cellContent t x) where

      balance : ∀ x → col (at s x) + row (at t x) ≡ col (at t x) + row (at s x)
      balance x = difference (col (at s x)) (row (at s x)) (col (at t x)) (row (at t x)) (same x)

      step : ∀ x → (∀ y → y Fin.< x → at s y ≡ at t y) →
        Tri (row (at s x) < row (at t x)) (row (at s x) ≡ row (at t x)) (row (at t x) < row (at s x)) →
        at s x ≡ at t x
      step x ih (tri< lt _ _) = ⊥-elim (no-shift s t st x ih lt (right-of (balance x) lt))
      step x ih (tri> _ _ gt) =
        ⊥-elim (no-shift t s ss x (λ y l → sym (ih y l)) gt (right-of (sym (balance x)) gt))
      step x ih (tri≈ _ e _)  = cell-inj cs (cong₂ _,_ same-column e)
        where
        same-column : col (at s x) ≡ col (at t x)
        same-column = ℕP.+-cancelʳ-≡ (row (at s x)) (col (at s x)) (col (at t x))
          (trans (cong (λ z → col (at s x) + z) e) (balance x))

      same-cell : ∀ x → Acc Fin._<_ x → at s x ≡ at t x
      same-cell x (acc rs) = step x (λ y l → same-cell y (rs l)) (ℕP.<-cmp (row (at s x)) (row (at t x)))

      same-entry : ∀ i → entry s i ≡ entry t i
      same-entry i = trans (sym (at-entry t (entry s i)))
        (cong (entry t) (trans (sym (same-cell (entry s i) (<-wellFounded (entry s i)))) (at-unique s i (entry s i) refl)))

  -- the contents determine the word of a standard tableau
  content-injective : ∀ s t → Standard s → Standard t →
    (∀ x → cellContent s x ≡ cellContent t x) → word s ≡ word t
  content-injective s t ss st same =
    trans (sym (VecP.tabulate∘lookup (word s)))
      (trans (VecP.tabulate-cong (same-entry s t ss st same)) (VecP.tabulate∘lookup (word t)))

  -- standard tableaux with different words differ in the content of some entry
  content-separates : ∀ s t → Standard s → Standard t → word s ≢ word t →
    ∃ λ x → cellContent s x ≢ cellContent t x
  content-separates s t ss st ne =
    FinP.¬∀⟶∃¬ n _ (λ x → cellContent s x ZP.≟ cellContent t x) (λ same → ne (content-injective s t ss st same))

-- The statements for the content of Arithmetic.PolytabloidContentTriangular
module _ (cs : Shape) (P : Partition cs) where
  open Tableaux (cell cs)

  private
    rowBound : ∀ i → proj₂ (cell cs i) < colLen cs 0
    rowBound i = ℕP.<-≤-trans (cell-bound cs i) (colLen-mono cs P 0 (proj₁ (cell cs i)))

  contentOf-injective : ∀ (s t : CT) → Standard (proj₁ s) → Standard (proj₁ t) →
    (∀ m → contentOf cs P s m ≡ contentOf cs P t m) → word (proj₁ s) ≡ word (proj₁ t)
  contentOf-injective s t = content-injective cs rowBound (proj₁ s) (proj₁ t)

  contentOf-separates : ∀ (s t : CT) → Standard (proj₁ s) → Standard (proj₁ t) →
    word (proj₁ s) ≢ word (proj₁ t) → ∃ λ m → contentOf cs P s m ≢ contentOf cs P t m
  contentOf-separates s t = content-separates cs rowBound (proj₁ s) (proj₁ t)
