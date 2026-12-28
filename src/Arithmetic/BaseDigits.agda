{-# OPTIONS --safe --without-K #-}
-- The n lowest digits of a natural number in any nonzero base, least significant first.
--   * `digits-value`: the digits of l < baseⁿ evaluate to l;
--   * `digits-unique`: a list of n digits is the digit list of its value, so on n digits evaluation is injective.
-- Evaluation is the standard-library function `Data.Digit.fromDigits`. `Data.Digit.toDigits` also gives an expansion,
-- but of unspecified length; two numbers are compared digit by digit only when their lists have equal length.
open import Data.Nat.Base using (ℕ; zero; suc; NonZero; _+_; _*_; _^_; _<_; _/_; _%_; s≤s)
module Arithmetic.BaseDigits (base : ℕ) {{_ : NonZero base}} where

import Data.Nat.Properties as N
open import Data.Nat.DivMod using (m≡m%n+[m/n]*n; m%n<n; m<n*o⇒m/o<n; m<n⇒m%n≡m; [m+kn]%n≡m%n)
open import Data.Digit using (fromDigits)
open import Data.Fin.Base using (Fin; toℕ; fromℕ<)
open import Data.Fin.Properties using (toℕ-fromℕ<; toℕ<n; toℕ-injective)
open import Data.List.Base using (List; []; _∷_; length)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)

digits : ℕ → ℕ → List (Fin base)
digits zero l = []
digits (suc n) l = fromℕ< (m%n<n l base) ∷ digits n (l / base)

digits-length : ∀ n l → length (digits n l) ≡ n
digits-length zero l = refl
digits-length (suc n) l = cong suc (digits-length n (l / base))

quotient-bound : ∀ n l → l < base ^ suc n → l / base < base ^ n
quotient-bound n l lt = m<n*o⇒m/o<n (subst (l <_) (N.*-comm base (base ^ n)) lt)

digits-value : ∀ n l → l < base ^ n → fromDigits (digits n l) ≡ l
digits-value zero zero lt = refl
digits-value zero (suc l) (s≤s ())
digits-value (suc n) l lt = trans
  (cong₂ (λ r t → r + t * base) (toℕ-fromℕ< (m%n<n l base)) (digits-value n (l / base) (quotient-bound n l lt)))
  (sym (m≡m%n+[m/n]*n l base))

digits-unique : ∀ ds → digits (length ds) (fromDigits ds) ≡ ds
digits-unique [] = refl
digits-unique (d ∷ ds) = cong₂ _∷_
  (toℕ-injective (trans (toℕ-fromℕ< (m%n<n l base)) low))
  (trans (cong (digits (length ds)) high) (digits-unique ds))
  where
  l = toℕ d + fromDigits ds * base
  low : l % base ≡ toℕ d
  low = trans ([m+kn]%n≡m%n (toℕ d) (fromDigits ds) base) (m<n⇒m%n≡m (toℕ<n d))
  high : l / base ≡ fromDigits ds
  high = N.*-cancelʳ-≡ (l / base) (fromDigits ds) base (N.+-cancelˡ-≡ (toℕ d) _ _
    (trans (cong (_+ l / base * base) (sym low)) (sym (m≡m%n+[m/n]*n l base))))

-- With l digits every l is covered in base at least 2.
self-bound : 1 < base → ∀ l → l < base ^ l
self-bound h zero = s≤s N.≤-refl
self-bound h (suc l) = N.≤-<-trans (self-bound h l) (N.^-monoʳ-< base h (N.n<1+n l))
