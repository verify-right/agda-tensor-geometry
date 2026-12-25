{-# OPTIONS --safe --without-K #-}

-- A bound on the indices suffices for finite support over ℕ.
-- For example, evaluating ranks 6 and 10 gives a bound of 10,
-- independent of the coefficients or any cancellation between them.
open import Arithmetic.OrderedAbGroup

module Arithmetic.PrimeVecSupport (G : OrderedAbGroup) where

open import Arithmetic.PrimeExponent using (pv)
open import Arithmetic.PrimeValuation using (factorization; exponent-unique; factorize)
open import Arithmetic.PrimeVec G
open import Arithmetic.PrimeVecEv G using (ev)
open import Data.List.Base using ([]; _∷_)
open import Data.Nat.Base using (ℕ; zero; suc; _<_; _⊔_)
open import Data.Nat.Divisibility using (>⇒∤)
open import Data.Nat.Primality using (prime?)
open import Data.Nat.Properties using (+-identityʳ; m⊔n<o⇒m<o; m⊔n<o⇒n<o)
open import Data.Product.Base using (∃; _,_)
open import Relation.Nullary using (yes; no)
import Relation.Binary.PropositionalEquality as PE

open OrderedAbGroup G
open Laws G
open import Algebra.Properties.AbelianGroup abGroup using (ε⁻¹≈ε)

-- A positive n smaller than p is itself the remaining factor at exponent 0.
pv-above : ∀ p n → n < p → pv p n PE.≡ 0
pv-above zero n ()
pv-above (suc zero) n _ = PE.refl
pv-above (suc (suc q)) n h with prime? (suc (suc q))
... | no _ = PE.refl
... | yes pp with n
...   | zero = PE.refl
...   | suc k = exponent-unique q (factorize q (suc k))
    (factorization 0 (suc k) (PE.sym (+-identityʳ (suc k))) (>⇒∤ h))

FiniteSupport : Vec → Set
FiniteSupport v = ∃ λ b → ∀ p → b < p → v p ≈ ε

finite-𝟎 : FiniteSupport 𝟎
finite-𝟎 = 0 , λ _ _ → refl

finite-lam : ∀ c n → FiniteSupport (lam c n)
finite-lam c n = n , λ p h → ·-ℕ-cong (pv-above p n h) c

finite-⊕ : ∀ {u v} → FiniteSupport u → FiniteSupport v → FiniteSupport (u ⊕ v)
finite-⊕ (m , f) (n , g) = m ⊔ n , λ p h →
  trans (∙-cong (f p (m⊔n<o⇒m<o m n h)) (g p (m⊔n<o⇒n<o m n h))) (identityˡ ε)

finite-⊖ : ∀ {v} → FiniteSupport v → FiniteSupport (⊖ v)
finite-⊖ (b , f) = b , λ p h → trans (⁻¹-cong (f p h)) ε⁻¹≈ε

finite-ev : ∀ L → FiniteSupport (ev L)
finite-ev [] = finite-𝟎
finite-ev ((n , c) ∷ L) = finite-⊕ (finite-lam c n) (finite-ev L)
