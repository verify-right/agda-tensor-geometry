{-# OPTIONS --safe --without-K #-}
-- Finite sums Σ_{i<n} f i in ℤ: linearity, congruence on the range, and exchange of order.
module Finite.SumZ where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc) renaming (_<_ to _<ₙ_)
open import Algebra.Bundles using (CommutativeMonoid)
open import Algebra.BoundedSum using (IsSum; hom; module CommutativeLaws)
open import Data.Integer.Base using (ℤ; +_; _+_; _*_; _-_; 0ℤ; -_)
open import Data.Integer.Properties using (*-distribˡ-+; *-zeroʳ; +-0-commutativeMonoid)
open import Data.Integer.Tactic.RingSolver
open import Relation.Binary.PropositionalEquality as PE using (_≡_)

sumZ : ℕ → (ℕ → ℤ) → ℤ
sumZ zero    f = 0ℤ
sumZ (suc n) f = sumZ n f + f n

ℤ+ = CommutativeMonoid.monoid +-0-commutativeMonoid

sumZ-rules : IsSum ℤ+ sumZ
sumZ-rules = record { at-zero = λ f → PE.refl ; at-suc = λ n f → PE.refl }

private module Sum = CommutativeLaws +-0-commutativeMonoid sumZ-rules

sumZ-cong : ∀ n {f g} → (∀ i → i <ₙ n → f i ≡ g i) → sumZ n f ≡ sumZ n g
sumZ-cong = Sum.cong

sumZ-add : ∀ n f g → sumZ n (λ i → f i + g i) ≡ sumZ n f + sumZ n g
sumZ-add = Sum.∙-homo

sumZ-scale : ∀ n k f → sumZ n (λ i → k * f i) ≡ k * sumZ n f
sumZ-scale n k f = PE.sym (hom ℤ+ ℤ+ sumZ-rules sumZ-rules (record { isMagmaHomomorphism = record
  { isRelHomomorphism = record { cong = PE.cong (k *_) } ; homo = *-distribˡ-+ k } ; ε-homo = *-zeroʳ k }) n f)

-- Exchange of summation order.
sumZ-swap : ∀ p q (f : ℕ → ℕ → ℤ) → sumZ p (λ i → sumZ q (f i)) ≡ sumZ q (λ j → sumZ p (λ i → f i j))
sumZ-swap = Sum.swap

-- Splitting off the first term.
sumZ-head : ∀ n (f : ℕ → ℤ) → sumZ (suc n) f ≡ f 0 + sumZ n (λ i → f (suc i))
sumZ-head = Sum.head

sumZ-sub : ∀ n f g → sumZ n (λ i → f i - g i) ≡ sumZ n f - sumZ n g
sumZ-sub n f g = PE.trans (sumZ-cong n (λ i _ → r (f i) (g i)))
  (PE.trans (sumZ-add n f (λ i → (- (+ 1)) * g i))
    (PE.cong (λ t → sumZ n f + t) (PE.trans (sumZ-scale n (- (+ 1)) g) (s (sumZ n g)))))
  where r : ∀ a b → a - b ≡ a + (- (+ 1)) * b
        r = solve-∀
        s : ∀ b → (- (+ 1)) * b ≡ - b
        s = solve-∀
