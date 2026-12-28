{-# OPTIONS --safe --without-K #-}
-- Convolution of fibre counts: the number of pairs (a, b) with f a + g b = c is the convolution of the
-- fibre counts of f and g.
--   #{(a,b) | f a + g b = c} = Σ_k #{a | f a = k} · #{b | g b = c − k}     (`count-convolution`)
-- This is the counting form of "the distribution of a sum of independent variables is the convolution
-- of the distributions"; it needs no characters. Applying a character ψ to both sides turns it into
-- multiplicativity of Σ ψ(f a) (see `Tensor.AnalyticBiasSum`).
-- Grouping the pairs by k = f a is `Probability.FibreSum.by-key`.
-- Hypothesis `sub`: c − k is the unique solution b of k + b = c.
module Counting.CountConvolution where

open import Data.Nat.Base using (ℕ; _+_; _*_)
import Data.Nat.Properties as NP
open import Data.Fin.Base using (Fin; remQuot)
open import Data.Fin.Properties using (_≟_; remQuot-combine)
open import Data.Product.Base using (_×_; _,_)
open import Function.Bundles using (_⇔_; module Equivalence)
open import Relation.Binary.PropositionalEquality using (_≡_; trans; sym; cong)
open import Relation.Nullary using (does; Dec)
open import Fin.InjectiveSum using (Σ-const)
open import Algebra.Properties.CommutativeMonoid.Sum NP.+-0-commutativeMonoid using (sum; sum-cong-≋)
open import Probability.FibreSum NP.+-*-commutativeSemiring using (point; by-key)
open import Counting.Finite using (Finite; size; to; count; indicator; sum-combine; does-⇔)
open import Counting.CountProduct using (finite-×)

-- count over a product, as an iterated sum over the enumerations.
count-pairs : ∀ {A B : Set} (EA : Finite A) (EB : Finite B) {p} {R : A × B → Set p} (R? : ∀ ab → Dec (R ab)) →
  count (finite-× EA EB) R? ≡ sum {size EA} (λ i → sum {size EB} (λ j → indicator (does (R? (to EA i , to EB j)))))
count-pairs EA EB R? = trans (sum-combine (size EA) (size EB) _)
  (sum-cong-≋ {n = size EA} (λ i → sum-cong-≋ {n = size EB} (λ j →
    cong (λ { (x , y) → indicator (does (R? (to EA x , to EB y))) }) (remQuot-combine i j))))

-- Σ_k [x = k] · h k = h x.
sum-point : ∀ {n} (x : Fin n) (h : Fin n → ℕ) → sum {n} (λ k → indicator (does (x ≟ k)) * h k) ≡ h x
sum-point = point

module Convolution {q : ℕ} (_⊞_ : Fin q → Fin q → Fin q) (sub : Fin q → Fin q → Fin q)
  (sub-⇔ : ∀ a b c → (a ⊞ b ≡ c) ⇔ (b ≡ sub c a)) where

  open Equivalence

  count-convolution : ∀ {A B : Set} (EA : Finite A) (EB : Finite B) (f : A → Fin q) (g : B → Fin q) (c : Fin q) →
    count (finite-× EA EB) (λ { (a , b) → (f a ⊞ g b) ≟ c })
    ≡ sum {q} (λ k → count EA (λ a → f a ≟ k) * count EB (λ b → g b ≟ sub c k))
  count-convolution EA EB f g c =
    trans (count-pairs EA EB (λ { (a , b) → (f a ⊞ g b) ≟ c }))
      (trans (sum-cong-≋ {n = size EA} (λ i → sum-cong-≋ {n = size EB} (λ j → solved (f (to EA i)) (g (to EB j)))))
             (by-key (λ i → f (to EA i)) (λ k → count EB (λ b → g b ≟ sub c k))))
    where
    solved : ∀ x y → indicator (does ((x ⊞ y) ≟ c)) ≡ indicator (does (y ≟ sub c x))
    solved x y = cong indicator (does-⇔ (to (sub-⇔ x y c)) (from (sub-⇔ x y c)) ((x ⊞ y) ≟ c) (y ≟ sub c x))

-- The fibre counts of f : A → Fin q add up to |A|.
fibres-total : ∀ {A : Set} {q} (EA : Finite A) (f : A → Fin q) →
  sum {q} (λ k → count EA (λ a → f a ≟ k)) ≡ size EA
fibres-total {q = q} EA f = trans (sum-cong-≋ {n = q} (λ k → sym (NP.*-identityʳ _)))
  (trans (sym (by-key (λ i → f (to EA i)) (λ _ → 1))) (trans (Σ-const (size EA) 1) (NP.*-identityʳ (size EA))))
