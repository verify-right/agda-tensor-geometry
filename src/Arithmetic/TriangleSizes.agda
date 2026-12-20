{-# OPTIONS --safe --without-K #-}
-- Binary counts for the progression-free packing in Eto A.5.
-- https://hexagonmath.org/pdf/2612.04265v1#page=44
open import Data.Nat.Base using (ℕ; suc; _+_; _*_; _^_; _≤_; s≤s; z≤n)
open import Relation.Binary.PropositionalEquality using (_≡_; cong; cong₂; trans; sym)
module Arithmetic.TriangleSizes (n m : ℕ) (size : suc n ≡ 2 ^ m) where

import Data.Nat.Properties as N
open import Arithmetic.Paraboloid n using (q; radix; capacity)
open import Arithmetic.TriangleSupport using (double)
import Arithmetic.TrianglePacking n as P

-- For a fixed digit alphabet only the word length varies.
D = 2 + 3 * (q * q)

private
  binary-power : ∀ a b k → a ≡ 2 ^ b → a ^ k ≡ 2 ^ (k * b)
  binary-power a b k e = trans (cong (_^ k) e)
    (trans (N.^-*-assoc 2 b k) (cong (2 ^_) (N.*-comm b k)))

  digits : ∀ k → radix ^ k ≡ 2 ^ (k * suc m)
  digits k = binary-power radix (suc m) k
    (trans (sym (double q)) (cong (2 *_) size))

  triple : ∀ a → a + a + a ≡ 3 * a
  triple a = trans (N.+-assoc a a a) (cong (a +_) (sym (double a)))

  factor : ∀ j → let k = suc j in 3 * suc (k * (q * q)) ≤ suc (k * D)
  factor j rewrite N.*-suc 3 (suc j * (q * q)) | N.*-distribˡ-+ (suc j) 2 (3 * (q * q)) =
    s≤s (N.+-mono-≤ (N.m≤n⇒m≤o*n (suc j) (N.≤-refl {2}))
      (N.≤-reflexive (trans (sym (N.*-assoc 3 (suc j) (q * q)))
        (trans (cong (_* (q * q)) (N.*-comm 3 (suc j))) (N.*-assoc (suc j) 3 (q * q))))))

labels : ∀ k → P.count k ≡ 2 ^ (k * m + k * m)
labels k = trans (cong₂ _*_ (binary-power q m k size) (binary-power q m k size))
  (sym (N.^-distribˡ-+-* 2 (k * m) (k * m)))

wires : ∀ k → P.width (suc k) ≤ 2 ^ (suc k * suc m) * suc (suc k * D)
wires k = N.≤-trans (N.≤-reflexive (trans (triple (capacity r))
  (trans (sym (N.*-assoc 3 (suc (r * (q * q))) (radix ^ r)))
    (N.*-comm (3 * suc (r * (q * q))) (radix ^ r)))))
  (N.*-mono-≤ (N.≤-reflexive (digits r)) (factor k))
  where r = suc k
