{-# OPTIONS --safe --without-K #-}
-- Finite sums Σ_{i<n} f i in ℤ: linearity, congruence on the range, and exchange of order.
module Finite.SumZ where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc) renaming (_<_ to _<ₙ_)
open import Data.Nat.Properties using (m<n⇒m<1+n; n<1+n)
open import Data.Integer.Base using (ℤ; +_; _+_; _*_; _-_; 0ℤ; -_)
open import Data.Integer.Properties using (*-distribˡ-+; *-zeroʳ)
open import Data.Integer.Tactic.RingSolver
open import Relation.Binary.PropositionalEquality as PE using (_≡_)

sumZ : ℕ → (ℕ → ℤ) → ℤ
sumZ zero    f = 0ℤ
sumZ (suc n) f = sumZ n f + f n

sumZ-cong : ∀ n {f g} → (∀ i → i <ₙ n → f i ≡ g i) → sumZ n f ≡ sumZ n g
sumZ-cong zero    _ = PE.refl
sumZ-cong (suc n) h = PE.cong₂ _+_ (sumZ-cong n (λ i i<n → h i (m<n⇒m<1+n i<n))) (h n (n<1+n n))

sumZ-add : ∀ n f g → sumZ n (λ i → f i + g i) ≡ sumZ n f + sumZ n g
sumZ-add zero f g = PE.refl
sumZ-add (suc n) f g = PE.trans (PE.cong (_+ (f n + g n)) (sumZ-add n f g)) (r (sumZ n f) (sumZ n g) (f n) (g n))
  where r : ∀ a b c d → (a + b) + (c + d) ≡ (a + c) + (b + d)
        r = solve-∀

sumZ-scale : ∀ n k f → sumZ n (λ i → k * f i) ≡ k * sumZ n f
sumZ-scale zero k f = PE.sym (*-zeroʳ k)
sumZ-scale (suc n) k f = PE.trans (PE.cong (_+ k * f n) (sumZ-scale n k f)) (PE.sym (*-distribˡ-+ k (sumZ n f) (f n)))

-- Exchange of summation order.
sumZ-swap : ∀ p q (f : ℕ → ℕ → ℤ) → sumZ p (λ i → sumZ q (f i)) ≡ sumZ q (λ j → sumZ p (λ i → f i j))
sumZ-swap zero q f = PE.sym (z q)
  where z : ∀ q → sumZ q (λ j → 0ℤ) ≡ 0ℤ
        z zero = PE.refl
        z (suc q) = PE.trans (PE.cong (_+ 0ℤ) (z q)) PE.refl
sumZ-swap (suc p) q f = PE.trans (PE.cong (_+ sumZ q (f p)) (sumZ-swap p q f))
  (PE.sym (sumZ-add q (λ j → sumZ p (λ i → f i j)) (f p)))

-- Splitting off the first term.
sumZ-head : ∀ n (f : ℕ → ℤ) → sumZ (suc n) f ≡ f 0 + sumZ n (λ i → f (suc i))
sumZ-head zero f = PE.trans (PE.refl) (r (f 0))
  where r : ∀ a → 0ℤ + a ≡ a + 0ℤ
        r = solve-∀
sumZ-head (suc n) f = PE.trans (PE.cong (_+ f (suc n)) (sumZ-head n f)) (r (f 0) (sumZ n (λ i → f (suc i))) (f (suc n)))
  where r : ∀ a b c → (a + b) + c ≡ a + (b + c)
        r = solve-∀

sumZ-sub : ∀ n f g → sumZ n (λ i → f i - g i) ≡ sumZ n f - sumZ n g
sumZ-sub n f g = PE.trans (sumZ-cong n (λ i _ → r (f i) (g i)))
  (PE.trans (sumZ-add n f (λ i → (- (+ 1)) * g i))
    (PE.cong (λ t → sumZ n f + t) (PE.trans (sumZ-scale n (- (+ 1)) g) (s (sumZ n g)))))
  where r : ∀ a b → a - b ≡ a + (- (+ 1)) * b
        r = solve-∀
        s : ∀ b → (- (+ 1)) * b ≡ - b
        s = solve-∀
