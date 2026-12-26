{-# OPTIONS --safe --without-K #-}
-- The strict order, minimum, maximum and absolute value of the standard
-- library's ℚ, as operations on the ordered domain ℚ.
--
-- A theorem proved over an ordered domain K with operations Op holds for the
-- library's own _<_, _⊓_, _⊔_ and ∣_∣ on ℚ by taking K = ℚ-domain and
-- Op = ℚ-operations.
module Arithmetic.RationalOperations where

open import Arithmetic.OrderedOperations using (Operations)
open import Arithmetic.RationalOrderedDomain using (ℚ-domain)
open import Data.Rational.Base using (_<_; ∣_∣)
import Data.Rational.Properties as Q
open import Relation.Binary.PropositionalEquality using (refl; sym; trans)

ℚ-operations : Operations ℚ-domain
ℚ-operations = record
  { _<_         = _<_
  ; <⇒≱         = λ a<b b≤a → Q.<-irrefl refl (Q.<-≤-trans a<b b≤a)
  ; ≰⇒>         = Q.≰⇒>
  ; minOperator = Q.⊓-operator
  ; maxOperator = Q.⊔-operator
  ; ∣_∣         = ∣_∣
  ; 0≤p⇒∣p∣≡p   = Q.0≤p⇒∣p∣≡p
  ; p≤0⇒∣p∣≡-p  = λ {p} p≤0 → trans (sym (Q.∣-p∣≡∣p∣ p)) (Q.0≤p⇒∣p∣≡p (Q.neg-antimono-≤ p≤0)) }
