{-# OPTIONS --safe --without-K #-}
-- Convolution of fibre counts: the number of pairs (a, b) with f a + g b = c is the convolution of the
-- fibre counts of f and g.
--   #{(a,b) | f a + g b = c} = Σ_k #{a | f a = k} · #{b | g b = c − k}     (`count-convolution`)
-- This is the counting form of "the distribution of a sum of independent variables is the convolution
-- of the distributions"; it needs no characters. Applying a character ψ to both sides turns it into
-- multiplicativity of Σ ψ(f a) (see `Tensor.AnalyticBiasSum`).
-- Hypothesis `sub`: c − k is the unique solution b of k + b = c.
module Counting.CountConvolution where

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_)
import Data.Nat.Properties as NP
open import Data.Nat.Properties using (*-+-semiring)
open import Data.Fin.Base using (Fin; remQuot)
open import Data.Fin.Properties using (_≟_; remQuot-combine)
open import Data.Product.Base using (_×_; _,_)
open import Function.Bundles using (_⇔_; module Equivalence)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans; sym; cong; cong₂)
open import Relation.Nullary using (does; Dec)
open import Algebra.Properties.Semiring.Sum *-+-semiring using (*-distribˡ-sum; *-distribʳ-sum)
open import Algebra.Properties.CommutativeMonoid.Sum NP.+-0-commutativeMonoid using (sum; sum-cong-≋; ∑-comm)
open import Counting.Finite using (Finite; size; to; count; indicator; sum-combine; does-⇔)
open import Counting.CountProduct using (finite-×)

-- count over a product, as an iterated sum over the enumerations.
count-pairs : ∀ {A B : Set} (EA : Finite A) (EB : Finite B) {p} {R : A × B → Set p} (R? : ∀ ab → Dec (R ab)) →
  count (finite-× EA EB) R? ≡ sum {size EA} (λ i → sum {size EB} (λ j → indicator (does (R? (to EA i , to EB j)))))
count-pairs EA EB R? = trans (sum-combine (size EA) (size EB) _)
  (sum-cong-≋ {n = size EA} (λ i → sum-cong-≋ {n = size EB} (λ j →
    cong (λ { (x , y) → indicator (does (R? (to EA x , to EB y))) }) (remQuot-combine i j))))

private
  sum-zeros : ∀ n → sum {n} (λ _ → 0) ≡ 0
  sum-zeros zero    = refl
  sum-zeros (suc n) = sum-zeros n

-- Σ_k [x = k] · h k = h x.
sum-point : ∀ {n} (x : Fin n) (h : Fin n → ℕ) → sum {n} (λ k → indicator (does (x ≟ k)) * h k) ≡ h x
sum-point {suc n} Fin.zero h = trans (cong₂ _+_ (NP.*-identityˡ (h Fin.zero)) (trans (sum-cong-≋ {n = n} (λ k → refl)) (sum-zeros n))) (NP.+-identityʳ _)
  where import Data.Fin.Base as Fin
sum-point {suc n} (Fin.suc x) h = sum-point x (λ k → h (Fin.suc k))
  where import Data.Fin.Base as Fin

-- Σ_i Σ_j a i · b j = (Σ a) · (Σ b).
sum-product : ∀ m n (a : Fin m → ℕ) (b : Fin n → ℕ) →
  sum {m} (λ i → sum {n} (λ j → a i * b j)) ≡ sum {m} a * sum {n} b
sum-product m n a b = trans (sum-cong-≋ {n = m} (λ i → sym (*-distribˡ-sum {n = n} (a i) b)))
                            (sym (*-distribʳ-sum {n = m} (sum {n} b) a))

module Convolution {q : ℕ} (_⊞_ : Fin q → Fin q → Fin q) (sub : Fin q → Fin q → Fin q)
  (sub-⇔ : ∀ a b c → (a ⊞ b ≡ c) ⇔ (b ≡ sub c a)) where

  open Equivalence

  pointwise : ∀ x y c →
    indicator (does ((x ⊞ y) ≟ c)) ≡ sum {q} (λ k → indicator (does (x ≟ k)) * indicator (does (y ≟ sub c k)))
  pointwise x y c = trans
    (cong indicator (does-⇔ (λ e → to (sub-⇔ x y c) e) (λ e → from (sub-⇔ x y c) e) ((x ⊞ y) ≟ c) (y ≟ sub c x)))
    (sym (sum-point x (λ k → indicator (does (y ≟ sub c k)))))

  count-convolution : ∀ {A B : Set} (EA : Finite A) (EB : Finite B) (f : A → Fin q) (g : B → Fin q) (c : Fin q) →
    count (finite-× EA EB) (λ { (a , b) → (f a ⊞ g b) ≟ c })
    ≡ sum {q} (λ k → count EA (λ a → f a ≟ k) * count EB (λ b → g b ≟ sub c k))
  count-convolution EA EB f g c =
    trans (count-pairs EA EB (λ { (a , b) → (f a ⊞ g b) ≟ c }))
    (trans (sum-cong-≋ {n = size EA} (λ i → sum-cong-≋ {n = size EB} (λ j → pointwise (f (to EA i)) (g (to EB j)) c)))
    (trans (sum-cong-≋ {n = size EA} (λ i → ∑-comm {m = size EB} {n = q} (λ j k → ind-f i k * ind-g j k)))
    (trans (∑-comm {m = size EA} {n = q} (λ i k → sum {size EB} (λ j → ind-f i k * ind-g j k)))
           (sum-cong-≋ {n = q} (λ k → sum-product (size EA) (size EB) (λ i → ind-f i k) (λ j → ind-g j k))))))
    where
    ind-f : Fin (size EA) → Fin q → ℕ
    ind-f i k = indicator (does (f (to EA i) ≟ k))
    ind-g : Fin (size EB) → Fin q → ℕ
    ind-g j k = indicator (does (g (to EB j) ≟ sub c k))

private
  sum-ones : ∀ n → sum {n} (λ _ → 1) ≡ n
  sum-ones zero    = refl
  sum-ones (suc n) = cong suc (sum-ones n)

-- The fibre counts of f : A → Fin q add up to |A|.
fibres-total : ∀ {A : Set} {q} (EA : Finite A) (f : A → Fin q) →
  sum {q} (λ k → count EA (λ a → f a ≟ k)) ≡ size EA
fibres-total {q = q} EA f = trans (∑-comm {m = q} {n = size EA} (λ k i → indicator (does (f (to EA i) ≟ k))))
  (trans (sum-cong-≋ {n = size EA} (λ i → trans (sum-cong-≋ {n = q} (λ k → sym (NP.*-identityʳ _))) (sum-point (f (to EA i)) (λ _ → 1))))
         (sum-ones (size EA)))
