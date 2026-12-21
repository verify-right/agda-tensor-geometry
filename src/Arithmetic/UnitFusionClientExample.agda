{-# OPTIONS --safe --without-K #-}
-- A spectator 3 passes through the closed contraction on alphabet 2.
-- Both sides equal 6.
module Arithmetic.UnitFusionClientExample where

open import Data.List.Base using ([])
open import Data.Nat.Properties using (+-*-commutativeSemiring)
open import Data.Product.Base using (_,_)
open import Data.Unit.Base using (tt)
open import Algebra.Bundles using (CommutativeSemiring)
open CommutativeSemiring +-*-commutativeSemiring using (_*_)
open import Matrix.Base (CommutativeSemiring.semiring +-*-commutativeSemiring) using (sum)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Arithmetic.UnitFusion +-*-commutativeSemiring using (Δ)
open import Arithmetic.UnitFusionClient +-*-commutativeSemiring using (fusion; spectator)
open import Arithmetic.WireRewrite +-*-commutativeSemiring using (Rewrite)

before : sum {1} (λ _ → 3 * Rewrite.lhs (fusion 2 [] []) (tt , tt)) ≡ 6
before = refl

after : sum {1} (λ _ → sum {1} (λ _ → 3 * Δ 2 [] tt)) ≡ 6
after = refl

passed : sum {1} (λ j → 3 * Rewrite.lhs (fusion 2 [] []) (tt , tt)) ≡
         sum {1} (λ a → sum {1} (λ j → 3 * Rewrite.term (fusion 2 [] []) a (tt , tt)))
passed = spectator 2 [] [] 1 (λ _ → 3) (λ _ → tt , tt)
