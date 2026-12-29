{-# OPTIONS --safe --without-K #-}
-- Repeating an empirical distribution preserves its entropy threshold.
module Arithmetic.TypeScaling where

open import Arithmetic.TypeCounting using (product-powers)
open import Arithmetic.TypeCountingLower using (lower-bound)
open import Arithmetic.Multinomial using (sum; multinomial)
open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _^_; _≤_; NonZero)
import Data.Nat.Properties as N
open import Data.List.Base using (List; []; _∷_; length; map)
open import Data.Nat.Tactic.RingSolver using (solve-∀)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; sym; trans; subst₂)

scale : ℕ → List ℕ → List ℕ
scale k = map (_* k)

total : ∀ k ms → sum (scale k ms) ≡ sum ms * k
total k [] = refl
total k (m ∷ ms) rewrite total k ms = sym (N.*-distribʳ-+ k m (sum ms))

private
  shuffle : ∀ a b c e → a * b * (c * e) ≡ a * c * (b * e)
  shuffle = solve-∀

  scaled : ∀ k ms → product-powers (scale k ms) ≡ (product-powers ms * k ^ sum ms) ^ k
  scaled k [] = sym (N.^-zeroˡ k)
  scaled k (m ∷ ms) rewrite scaled k ms | sym (N.^-*-assoc (m * k) m k)
    | N.^-distribʳ-* m m k | N.^-distribˡ-+-* k m (sum ms)
    | sym (N.^-distribʳ-* k (m ^ m * k ^ m) (product-powers ms * k ^ sum ms)) =
    cong (_^ k) (shuffle (m ^ m) (k ^ m) (product-powers ms) (k ^ sum ms))

  positive : ∀ ms → NonZero (product-powers ms)
  positive [] = _
  positive (zero ∷ ms) = N.m*n≢0 1 (product-powers ms) {{_}} {{positive ms}}
  positive (suc m ∷ ms) = N.m*n≢0 (suc m ^ suc m) (product-powers ms)
    {{N.m^n≢0 (suc m) (suc m)}} {{positive ms}}

Entropy : ℕ → List ℕ → Set
Entropy a ms = a ^ sum ms * product-powers ms ≤ sum ms ^ sum ms

repeat-entropy : ∀ a ms k → Entropy a ms → Entropy a (scale k ms)
repeat-entropy a ms k h = subst₂ _≤_ (sym lhs) (sym rhs)
  (N.^-monoˡ-≤ k (N.*-monoˡ-≤ (k ^ n) h))
  where
  n = sum ms
  lhs : a ^ sum (scale k ms) * product-powers (scale k ms) ≡
    (a ^ n * product-powers ms * k ^ n) ^ k
  lhs rewrite total k ms | scaled k ms | sym (N.^-*-assoc a n k)
    | N.*-assoc (a ^ n) (product-powers ms) (k ^ n) =
    sym (N.^-distribʳ-* k (a ^ n) (product-powers ms * k ^ n))
  rhs : sum (scale k ms) ^ sum (scale k ms) ≡ (n ^ n * k ^ n) ^ k
  rhs rewrite total k ms | sym (N.^-*-assoc (n * k) n k) | N.^-distribʳ-* n n k = refl

copies : ∀ a ms → Entropy a ms → a ^ sum ms ≤ suc (sum ms) ^ length ms * multinomial ms
copies a ms h = N.*-cancelʳ-≤ _ _ (product-powers ms) {{positive ms}}
  (N.≤-trans h (N.≤-trans (lower-bound ms)
    (N.≤-reflexive (sym (N.*-assoc (suc (sum ms) ^ length ms) (multinomial ms) (product-powers ms))))))
