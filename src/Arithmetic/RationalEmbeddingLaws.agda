{-# OPTIONS --safe --without-K #-}
-- An embedding ι of ℚ in an ordered domain K preserves negation and is injective.
--
-- Both follow from additivity and from ι x = 0 ⇒ x = 0:
-- ι (−x) + ι x = ι 0 = 0, and ι x = ι y gives ι (x − y) = 0.
open import Arithmetic.OrderedDomain using (OrderedDomain; module Lemmas)
open import Arithmetic.OrderedDomainEmbedding using (Embedding)

module Arithmetic.RationalEmbeddingLaws (K : OrderedDomain) (E : Embedding K) where

open import Algebra.Bundles using (CommutativeRing)
import Algebra.Properties.Ring as RingProperties
import Data.Rational.Base as ℚ
import Data.Rational.Properties as Q
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂)

open OrderedDomain K
open Lemmas K using (+-inverseʳ)
open Embedding E
private
  module K = RingProperties (CommutativeRing.ring commutativeRing)
  module ℚᴿ = RingProperties Q.+-*-ring

ι-neg : ∀ x → ι (ℚ.- x) ≡ - ι x
ι-neg x = K.+-inverseˡ-unique _ _ (trans (sym (ι-+ (ℚ.- x) x)) (trans (cong ι (Q.+-inverseˡ x)) ι-0))

ι-inj : ∀ {x y} → ι x ≡ ι y → x ≡ y
ι-inj {x} {y} e = ℚᴿ.x∙y⁻¹≈ε⇒x≈y x y
  (ι-inj0 (trans (ι-+ x (ℚ.- y)) (trans (cong₂ _+_ e (ι-neg y)) (+-inverseʳ (ι y)))))
