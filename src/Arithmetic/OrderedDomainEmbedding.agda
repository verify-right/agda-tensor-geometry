{-# OPTIONS --safe --without-K #-}
-- Embeddings of ℚ into an ordered domain K, and the additive ordered group of K.
--
-- An `Embedding K` is a monotone ring homomorphism ι : ℚ → K that reflects 0.
module Arithmetic.OrderedDomainEmbedding where

open import Arithmetic.OrderedDomain using (OrderedDomain; module Lemmas)
open import Arithmetic.OrderedGroup using (OrderedAbelianGroup)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ) renaming (_+_ to _+ℚ_; _*_ to _*ℚ_; _≤_ to _≤ℚ_)
open import Level using (0ℓ)
open import Relation.Binary.PropositionalEquality using (_≡_)

record Embedding (K : OrderedDomain) : Set where
  open OrderedDomain K
  field
    ι      : ℚ → Carrier
    ι-0    : ι 0ℚ ≡ 0#
    ι-1    : ι 1ℚ ≡ 1#
    ι-+    : ∀ x y → ι (x +ℚ y) ≡ ι x + ι y
    ι-*    : ∀ x y → ι (x *ℚ y) ≡ ι x * ι y
    ι-≤    : ∀ {x y} → x ≤ℚ y → ι x ≤ ι y
    ι-inj0 : ∀ {x} → ι x ≡ 0# → x ≡ 0ℚ

additiveGroup : OrderedDomain → OrderedAbelianGroup 0ℓ 0ℓ
additiveGroup K = record
  { Carrier = Carrier ; _≤_ = _≤_ ; _+_ = _+_ ; 0# = 0# ; -_ = -_
  ; +-assoc = +-assoc ; +-comm = +-comm ; +-identityˡ = +-identityˡ
  ; +-inverseʳ = +-inverseʳ ; ≤-reflexive = ≤-reflexive
  ; ≤-trans = ≤-trans ; ≤-antisym = ≤-antisym ; +-mono-≤ = +-mono-≤ }
  where
  open OrderedDomain K
  open Lemmas K
