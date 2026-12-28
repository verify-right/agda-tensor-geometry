{-# OPTIONS --safe --without-K #-}
-- The seminormal norms of a rectangle equal the recursive product, with the swap formula proved on the recursive product.
--
-- Shape a × k.  For a growth path t let norm t be the squared norm of the monic eigenvector of the tableau of t
-- (`Arithmetic.SeminormalPathNorm`) and product-rec t the recursive product `Arithmetic.SeminormalRecursiveProduct.product-rec`.
--
-- Theorems, over ℚ.
--   * `swap-formula`:  `Arithmetic.SeminormalDet.SwapFormula Swap norm product-rec`.  The ratio of product-rec across an exchange is
--     `Arithmetic.SeminormalExchangeProduct.exchange-product` (all partitions); the ratio of the norms is `norm-raising` of
--     `Arithmetic.SeminormalNorm`; the inverse is `Arithmetic.SeminormalRecursiveInverse`.  The tableau product `ratios` is not used.
--   * `path-norm`:  norm t = product-rec t for every growth path t.
-- Proof of `path-norm`.  `Arithmetic.SeminormalDet.norm≡R` carries the equality along swaps from one path.  The base path is the
-- column-filled tableau; there the equality is `Arithmetic.SeminormalNorm.seminormal-norm` followed by the telescoping
-- `Arithmetic.SeminormalTelescope.telescoped` and `ratios-product-rec`.  This is the only use of the tableau product.
-- The statements are given for any list of all standard tableaux without repetition; `Rectangle` takes `standardTableaux`.
-- References: A. Okounkov, A. Vershik, Selecta Math. 2 (1996) 581–605, revised version https://arxiv.org/abs/math/0503040,
-- Prop. 6.1.  The ratio 1 − 1/D² of the squared norms follows from it and from orthogonality; the product is not stated there.
-- Setting: Chen–Yuan, arXiv:2611.28474v2
-- (theorem numbers not checked here).
module Arithmetic.SeminormalDirectNorm where

open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.List.Base using (List)
open import Data.List.Relation.Unary.Any using (Any)
open import Data.List.Relation.Unary.AllPairs using (AllPairs)
open import Data.Rational.Base using (ℚ; _*_)
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Relation.Nullary using (¬_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong)
open import Tensor.SpechtColumns using (size)
open import Arithmetic.SpechtVector using () renaming (rect to columns)
open import Arithmetic.SpechtStandard using (StdTab; _≈π_)
open import Arithmetic.SpechtStandardBasis using (module Basis)
open import Arithmetic.StandardTableauList using (standardTableaux; distinct; complete)
open import Arithmetic.SeminormalProduct using (column-filled; weight)
open import Arithmetic.SeminormalNorm using (module SeminormalNorms; Raising-cong)
open import Arithmetic.SeminormalPathNorm using (Raising-source; module PathNorms)
open import Arithmetic.SeminormalDet using (SwapFormula; norm≡R)
open import Arithmetic.YoungDiagram using (SYT)
open import Arithmetic.SYTConnect using (Swap)
open import Arithmetic.RectangularSYT using (rect)
open import Arithmetic.RectangularGrowthPath using (toTableau; fromTableau; swap⇒raising; raising⇒exchange)
open import Arithmetic.SeminormalProduct using (Raising)
open import Arithmetic.SeminormalExchangeProduct using (exchange-product)
open import Arithmetic.SeminormalRecursiveInverse using (product-rec⁻¹; product-rec⁻¹-product-rec)
open import Arithmetic.SeminormalRecursiveProduct using (product-rec; ratios-product-rec)

module Direct (a k : ℕ) (ts : List (StdTab a k)) (nodup : AllPairs (λ s t → ¬ s ≈π t) ts)
  (all : ∀ s → Any (s ≈π_) ts) where
  open Basis a k ts nodup all using (position) renaming (m to n)
  private module N = SeminormalNorms a k ts nodup all
  private module P = PathNorms a k ts nodup all

  private
    Path : Set
    Path = SYT (size (columns a k)) (rect a k)

    index : Path → _
    index t = proj₁ (position (toTableau t))

    same : ∀ t → toTableau t ≈π N.standard (index t)
    same t = proj₂ (position (toTableau t))

  norm : Path → ℚ
  norm = P.norm

  private
    raising-index : ∀ t u → Raising (toTableau t) (toTableau u) → index t N.~ index u
    raising-index t u E = Raising-cong (same u) (Raising-source (same t) E)

    swap-product : ∀ p q w → p * (w * q) ≡ (w * p) * q
    swap-product = solve-∀

    -- Across a raising exchange t → u both norm and product-rec are multiplied by the same weight.
    raising-cross : ∀ t u → Raising (toTableau t) (toTableau u) → norm u * product-rec t ≡ norm t * product-rec u
    raising-cross t u E = trans (cong (norm u *_) (exchange-product t u (raising⇒exchange t u E)))
      (trans (swap-product (norm u) (product-rec u) (weight (Raising.gap E))) (cong (_* product-rec u) (sym (N.norm-raising (raising-index t u E)))))

  swap-formula : SwapFormula Swap norm product-rec
  swap-formula = record
    { R⁻¹ = λ t → product-rec⁻¹ t
    ; R⁻¹-R = product-rec⁻¹-product-rec
    ; cross = λ {t} {u} S → go t u (swap⇒raising S) }
    where
    go : ∀ t u → t ≡ u ⊎ Raising (toTableau t) (toTableau u) ⊎ Raising (toTableau u) (toTableau t) → norm u * product-rec t ≡ norm t * product-rec u
    go t .t (inj₁ refl) = refl
    go t u (inj₂ (inj₁ E)) = raising-cross t u E
    go t u (inj₂ (inj₂ E)) = sym (raising-cross u t E)

  -- The base path: the column-filled tableau.
  private
    base : Path
    base = fromTableau (column-filled a k)

    base-case : norm base ≡ product-rec base
    base-case = trans (N.seminormal-norm (index base)) (trans (P.formula-product base) (ratios-product-rec base))

  path-norm : ∀ t → norm t ≡ product-rec t
  path-norm = norm≡R swap-formula base base-case

module Rectangle (a k : ℕ) = Direct a k (standardTableaux a k) (distinct a k) (complete a k)
