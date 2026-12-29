{-# OPTIONS --safe --without-K #-}
module Arithmetic.MonomialPowers where

open import Arithmetic.MonomialCone
open import Arithmetic.MonomialDuality
open import Data.Nat.Base using (ℕ; zero; suc; _*_; _+_)
open import Data.List.Base using (List)
open import Data.Product.Base using (∃; _,_)
open import Relation.Binary.PropositionalEquality using (_≡_; cong; sym; trans; subst₂)

private variable d : ℕ

raise : ∀ {S : List (Rule d)} {w x y} → Le S (w ∙ x) (w ∙ y) →
  ∀ n → Le S (w ∙ power n x) (w ∙ power n y)
raise h zero = id
raise {S = S} {w} {x} {y} h (suc n) = chain
  (subst₂ (Le S) (assoc w x a) (swap y a) (product h id))
  (subst₂ (Le S) (assoc w a y) (swap b y) (product (raise {w = w} {x} {y} h n) id))
  where
  a = power n x
  b = power n y
  swap : ∀ p q → (w ∙ p) ∙ q ≡ w ∙ (q ∙ p)
  swap p q = trans (assoc w p q) (cong (w ∙_) (comm p q))

nested : ∀ m n (x : Word d) → power m (power n x) ≡ power (m * n) x
nested zero n x = Relation.Binary.PropositionalEquality.refl
nested (suc m) n x = trans (cong (power n x ∙_) (nested m n x)) (sym (power-add n (m * n) x))

distribute : ∀ n (x y : Word d) → power n (x ∙ y) ≡ power n x ∙ power n y
distribute zero x y = sym (unitˡ unit)
distribute (suc n) x y = trans (cong ((x ∙ y) ∙_) (distribute n x y))
  (exchange x y (power n x) (power n y))

Exact : List (Rule d) → Word d → Word d → Set
Exact S x y = ∃ λ k → Le S (power (suc k) x) (power (suc k) y)

Removable : List (Rule d) → Set
Removable S = ∀ w x y → Le S (w ∙ x) (w ∙ y) → Exact S x y

necessary : ∀ {S : List (Rule d)} → (∀ x y → Universal S x y → Exact S x y) → Removable S
necessary {S = S} f w x y h = f x y (catalytic-sound {S = S} {x} {y}
  (0 , w , subst₂ (Le S) (cong (w ∙_) (sym (unitʳ x))) (cong (w ∙_) (sym (unitʳ y))) h))

sufficient : ∀ {S : List (Rule d)} → Removable S → ∀ x y → Universal S x y → Exact S x y
sufficient {S = S} f x y h with complete {S = S} {x} {y} h
... | k , w , p with f w (power (suc k) x) (power (suc k) y) p
...   | j , q = (k + j * suc k) , subst₂ (Le S)
  (nested (suc j) (suc k) x) (nested (suc j) (suc k) y) q
