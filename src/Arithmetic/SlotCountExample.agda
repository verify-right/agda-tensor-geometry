{-# OPTIONS --safe --without-K #-}
-- Closed values of the slot count under the list-polynomial coefficient laws.
-- No copies: slots 0 3 = choose 3 0. No free exponent: slots 4 0 = choose 4 4 = 1.
-- Four copies and exponent 6: slots 4 6 = 210, which is C(10, 4).
module Arithmetic.SlotCountExample where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Integer.Properties using (+-*-commutativeRing)
open import Data.Nat.Base using (ℕ; _+_)
open import Data.Product.Base using (_×_; _,_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
import Polynomial.ListRing
open import Probability.FixedWeight using (choose)
open import Arithmetic.ListMapDegeneration +-*-commutativeRing using (laws)

private
  R = CommutativeRing.commutativeSemiring +-*-commutativeRing
  P = CommutativeRing.commutativeSemiring (Polynomial.ListRing.polyRing +-*-commutativeRing)

open import Tensor.Extraction R P laws using (slots)
open import Arithmetic.SlotCount R P laws using (slots≡choose)

slots-0-3 : slots 0 3 ≡ choose 3 0
slots-0-3 = refl

slots-4-0 : slots 4 0 ≡ choose 4 4 × choose 4 4 ≡ 1
slots-4-0 = refl , refl

slots-4-6 : slots 4 6 ≡ 210
slots-4-6 = refl

_ : ∀ m t → slots m t ≡ choose (t + m) m
_ = slots≡choose
