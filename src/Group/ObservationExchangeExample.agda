{-# OPTIONS --safe --without-K #-}
-- G = ℤ/2 (XOR on Bool) observed by o = id and p = const 0, both into ℤ/2.
--   |im o| = 2, |p (ker o)| = |p {0}| = 1;   |im p| = 1, |o (ker p)| = |o (ℤ/2)| = 2;   2·1 = 1·2.
--   im ⟨o,p⟩ = ℤ/2 × {0} and im ⟨p,o⟩ = {0} × ℤ/2 both have 2 elements.
module Group.ObservationExchangeExample where

open import Data.Bool.Base using (false)
open import Data.Nat.Base using (_*_)
open import Data.Bool.Properties using (xor-∧-commutativeRing)
open import Algebra.Bundles using (CommutativeRing)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Probability.Finite using (bool)
import Group.SuccessiveObservationsChain as Chain
open import Group.ObservationExchange using (exchange; cross)

private
  Z2 = CommutativeRing.+-group xor-∧-commutativeRing

  identity constant : Chain.Obs Z2 bool
  identity = record { H = Z2 ; FH = bool ; f = λ x → x ; f-cong = λ e → e ; f-hom = λ _ _ → refl }
  constant = record { H = Z2 ; FH = bool ; f = λ _ → false ; f-cong = λ _ → refl ; f-hom = λ _ _ → refl }

  imSize = Chain.imSize Z2 bool
  kerImage = Chain.kerImage Z2 bool
  pair = Chain.pair Z2 bool

image-identity : imSize identity ≡ 2
image-identity = refl

image-constant : imSize constant ≡ 1
image-constant = refl

kernel-image-identity-constant : kerImage identity constant ≡ 1
kernel-image-identity-constant = refl

kernel-image-constant-identity : kerImage constant identity ≡ 2
kernel-image-constant-identity = refl

paired-images : imSize (pair identity constant) ≡ imSize (pair constant identity)
paired-images = exchange Z2 bool identity constant

paired-image-size : imSize (pair constant identity) ≡ 2
paired-image-size = refl

cross-identity-constant : imSize identity * kerImage identity constant ≡ imSize constant * kerImage constant identity
cross-identity-constant = cross Z2 bool identity constant
