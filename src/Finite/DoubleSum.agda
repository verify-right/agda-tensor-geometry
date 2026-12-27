{-# OPTIONS --safe --without-K #-}
-- Double sums Σ_{i<p} Σ_{j<q} f i j in ℤ. Congruence, additivity and scaling hold because a composition of linear
-- functionals is linear (`Algebra.LinearFunctional.compose`).
module Finite.DoubleSum where

open import Algebra.LinearFunctional using (module IsLinear; compose; bounded)
open import Data.Integer.Base using (ℤ; _+_; _*_; _-_)
open import Data.Integer.Properties using (+-*-semiring)
open import Data.Nat.Base using (ℕ; _<_)
open import Data.Product.Base using (_,_; uncurry)
open import Finite.SumZ using (sumZ; sumZ-rules; sumZ-cong; sumZ-sub)
open import Relation.Binary.PropositionalEquality using (_≡_; trans)

sum2 : ℕ → ℕ → (ℕ → ℕ → ℤ) → ℤ
sum2 p q f = sumZ p (λ i → sumZ q (f i))

private module Linear p q = IsLinear (compose +-*-semiring (bounded +-*-semiring sumZ-rules p) (λ _ → bounded +-*-semiring sumZ-rules q))

sum2-cong : ∀ p q {f g} → (∀ i j → i < p → j < q → f i j ≡ g i j) → sum2 p q f ≡ sum2 p q g
sum2-cong p q h = Linear.local p q (λ (i , j) (i<p , j<q) → h i j i<p j<q)

sum2-add : ∀ p q f g → sum2 p q (λ i j → f i j + g i j) ≡ sum2 p q f + sum2 p q g
sum2-add p q f g = Linear.+-homo p q (uncurry f) (uncurry g)

sum2-scale : ∀ p q k f → sum2 p q (λ i j → k * f i j) ≡ k * sum2 p q f
sum2-scale p q k f = Linear.scale p q k (uncurry f)

sum2-sub : ∀ p q f g → sum2 p q (λ i j → f i j - g i j) ≡ sum2 p q f - sum2 p q g
sum2-sub p q f g = trans (sumZ-cong p (λ i _ → sumZ-sub q (f i) (g i))) (sumZ-sub p _ _)
