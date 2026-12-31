{-# OPTIONS --safe --without-K #-}
-- The inclusion ι : ℤ → ℚ of `Arithmetic.RationalInclusion` preserves and
-- reflects the order and preserves differences.
module Arithmetic.HingeBridgeCast where

open import Data.Integer.Base as ℤ using (ℤ)
import Data.Integer.Properties as ZP
open import Data.Rational.Base as ℚ using (ℚ; *≤*)
import Data.Rational.Properties as Q
open import Relation.Binary.PropositionalEquality using (_≡_; sym; trans; cong; subst₂)
open import Arithmetic.RationalInclusion using (ι; ι-+; ι-neg)

ι-mono : ∀ {x y} → x ℤ.≤ y → ι x ℚ.≤ ι y
ι-mono {x} {y} h = *≤* (subst₂ ℤ._≤_ (sym (ZP.*-identityʳ x)) (sym (ZP.*-identityʳ y)) h)

ι-reflect : ∀ {x y} → ι x ℚ.≤ ι y → x ℤ.≤ y
ι-reflect {x} {y} h = subst₂ ℤ._≤_ (ZP.*-identityʳ x) (ZP.*-identityʳ y) (Q.drop-*≤* h)

ι-sub : ∀ x y → ι (x ℤ.- y) ≡ ι x ℚ.- ι y
ι-sub x y = trans (ι-+ x (ℤ.- y)) (cong (ι x ℚ.+_) (ι-neg y))
