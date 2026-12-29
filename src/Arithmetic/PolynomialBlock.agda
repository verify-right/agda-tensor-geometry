{-# OPTIONS --safe --without-K #-}
-- Catalytic comparison of the n-th power of a polynomial with a multiple of a single block.
--
-- Let P = t₁ + ⋯ + t_s in a commutative semiring with a monotone preorder ≳ and nonzero predicate NZ.
-- By the multinomial theorem (`Algebra.MultinomialTheorem`), Pⁿ is the sum of the L terms
-- multinomial(c)·t^c over the count vectors c ∈ `comps s n`, and L ≤ (n+1)^s (`comps-length`).
-- If every such term is catalytically above y, then Pⁿ is catalytically above L·y
-- (`poly-block`; `Algebra.CatalyticSumList.cat-sum`).  Each per-term hypothesis is what
-- `Arithmetic.MonomialCatalyst.monomial-catalytic` supplies after `Algebra.CatalyticSum.root`;
-- `Arithmetic.BlockTolerance.block-tolerance` absorbs the factor L.
open import Algebra.Bundles using (CommutativeSemiring)
open import Relation.Binary.Core using (Rel)
open import Level using (_⊔_)
module Arithmetic.PolynomialBlock {c ℓ p} (R : CommutativeSemiring c ℓ)
  (_≳_ : Rel (CommutativeSemiring.Carrier R) p) where

open CommutativeSemiring R
open import Algebra.CatalyticOrder R _≳_
import Algebra.CatalyticSumList
open import Algebra.MultinomialTheorem R
open import Algebra.Properties.Semiring.Exp semiring using (_^_)
import Data.List.Properties as LP
open import Relation.Binary.PropositionalEquality.Core as ≡ using ()
open import Data.List.Base using (List; []; _∷_; map; length; replicate)
open import Data.List.Relation.Unary.All as All using (All; []; _∷_)
open import Data.List.Relation.Binary.Pointwise using (Pointwise; []; _∷_)

-- All terms of a list compare with y: pointwise comparison with copies of y.
pointwise-replicate : ∀ {P : Carrier → Carrier → Set (c ⊔ ℓ ⊔ p)} {y} {xs} →
  All (λ x → P x y) xs → Pointwise P xs (replicate (length xs) y)
pointwise-replicate [] = []
pointwise-replicate (h ∷ hs) = h ∷ pointwise-replicate hs

module _ (M : Monotone) (NZ : Carrier → Set (c ⊔ ℓ ⊔ p))
  (one : NZ 1#) (mul : ∀ {a b} → NZ a → NZ b → NZ (a * b))
  (add : ∀ {a b} → NZ a → NZ (a + b)) where

  open Nonzero M NZ one mul add
  open Monotone M
  private module CSL = Algebra.CatalyticSumList R _≳_
  sumL = CSL.sumL M NZ one mul add
  nat-mul = CSL.nat-mul M NZ one mul add
  cat-sum = CSL.cat-sum M NZ one mul add

  -- Cat is stable under ≈ in the first argument.
  cat-≈ˡ : ∀ {x x′ y} → x′ ≈ x → Cat x y → Cat x′ y
  cat-≈ˡ e h = cat-trans (cat-of-≳ (incl e)) h

  -- A sum of terms, each catalytically above y, is catalytically above length · y.
  cat-terms : ∀ {y} xs → All (λ x → Cat x y) xs → Cat (sumL xs) (nat-mul (length xs) y)
  cat-terms xs hs = cat-sum (pointwise-replicate hs)

  -- Pⁿ against L·y, from the terms of its multinomial expansion.
  poly-block : ∀ ts n {y} →
    All (λ c → Cat (term ts c) y) (comps (length ts) n) →
    Cat (lsum ts ^ n) (nat-mul (length (comps (length ts) n)) y)
  poly-block ts n {y} hs = cat-≈ˡ (multinomial-theorem ts n)
    (≡.subst (λ k → Cat (sumL (map (term ts) (comps (length ts) n))) (nat-mul k y))
      (LP.length-map (term ts) (comps (length ts) n))
      (cat-terms (map (term ts) (comps (length ts) n)) (All-map hs)))
    where
    All-map : ∀ {xs} → All (λ c → Cat (term ts c) y) xs → All (λ x → Cat x y) (map (term ts) xs)
    All-map [] = []
    All-map (h ∷ hs) = h ∷ All-map hs
