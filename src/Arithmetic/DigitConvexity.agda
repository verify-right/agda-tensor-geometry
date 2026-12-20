{-# OPTIONS --safe --without-K #-}
-- Strict convexity of the square in the natural numbers.
-- Used in the digit construction for Eto, Lemma A.5.
-- https://hexagonmath.org/pdf/2612.04265v1#page=44
module Arithmetic.DigitConvexity where

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _≤_; _<_; s≤s; z≤n)
import Data.Nat.Properties as N
open import Relation.Binary.Definitions using (tri<; tri>; tri≈)
open import Data.Nat.Solver using (module +-*-Solver)
open import Data.Product.Base using (_×_; _,_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; sym; trans; subst; subst₂)

private
  open +-*-Solver
  variance : ∀ a d →
    (a + (a + d)) * (a + (a + d)) + d * d ≡ 2 * (a * a + (a + d) * (a + d))
  variance = solve 2 (λ x y → (x :+ (x :+ y)) :* (x :+ (x :+ y)) :+ y :* y :=
    con 2 :* (x :* x :+ (x :+ y) :* (x :+ y))) refl

  twice : ∀ c → (c + c) * (c + c) ≡ 2 * (c * c + c * c)
  twice = solve 1 (λ x → (x :+ x) :* (x :+ x) := con 2 :* (x :* x :+ x :* x)) refl

  strict : ∀ {a b c} → a < b → a + b ≡ c + c → c * c + c * c < a * a + b * b
  strict {a} {b} {c} lt eq with N.m≤n⇒∃[o]m+o≡n lt
  ... | d , e = subst (λ u → c * c + c * c < a * a + u * u) same
    (N.*-cancelˡ-< 2 _ _ big)
    where
    same = trans (N.+-suc a d) e
    mid = trans (cong (a +_) same) eq
    big : 2 * (c * c + c * c) < 2 * (a * a + (a + suc d) * (a + suc d))
    big = subst₂ _<_ (trans (cong (λ t → t * t) mid) (twice c))
      (variance a (suc d)) (N.m<m+n _ (s≤s z≤n))

convex : ∀ a b c → a + b ≡ c + c →
  ((a ≡ c) × (b ≡ c)) ⊎ (c * c + c * c < a * a + b * b)
convex a b c eq with N.<-cmp a b
... | tri< lt _ _ = inj₂ (strict {c = c} lt eq)
... | tri> _ _ gt = inj₂ (subst (c * c + c * c <_) (N.+-comm (b * b) (a * a))
    (strict {c = c} gt (trans (N.+-comm b a) eq)))
... | tri≈ _ refl _ = inj₁ (e , e)
  where
  open import Arithmetic.TriangleSupport using (double)
  e = N.*-cancelˡ-≡ a c 2 (trans (double a) (trans eq (sym (double c))))
