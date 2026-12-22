{-# OPTIONS --safe --without-K #-}
-- L = 2 over ℕ. F (combine i j) is 5 when i and j are zero, and the other
-- three centre indices are 1, 2 and 4. Both node pairs zero select 5.
-- The first node pair is zero and suc zero; those indices differ, so the
-- sum is 0 for every second pair.
module Arithmetic.SquareCentreSelectExample where

open import Data.Nat.Base using (ℕ; _*_)
open import Data.Nat.Properties using (+-*-commutativeSemiring)
open import Data.Fin.Base using (Fin; zero; suc; combine; remQuot)
open import Data.Product.Base using (proj₁; proj₂)
open import Data.Sum.Base using (inj₁)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; trans)
open import Arithmetic.SquareCentreSelect +-*-commutativeSemiring
  using (selected; agreed; differ)

column : Fin 2 → Fin 2 → ℕ
column zero    zero    = 5
column zero    (suc _) = 1
column (suc _) zero    = 2
column (suc _) (suc _) = 4

F : Fin (2 * 2) → ℕ
F o = column (proj₁ (remQuot {2} 2 o)) (proj₂ (remQuot {2} 2 o))

z : Fin 2
z = zero {1}

o′ : Fin 2
o′ = suc (zero {0})

-- The centre column combine zero zero is 5.
centre-value : F (combine z z) ≡ 5
centre-value = refl

-- ℓ = ℓ′ = m = m′ = zero. The sum is the centre value 5.
agreed-outcome : selected F z z z z ≡ 5
agreed-outcome = trans (agreed F {ℓ = z} {ℓ′ = z} {m = z} {m′ = z} refl refl) centre-value

-- ℓ = zero and ℓ′ = suc zero. Equality of those indices is empty.
indices-differ : z ≢ o′
indices-differ ()

-- The first node pair differs, so the sum is 0 for every m, m′.
different-outcome : ∀ (m m′ : Fin 2) → selected F z o′ m m′ ≡ 0
different-outcome m m′ = differ F {ℓ = z} {ℓ′ = o′} {m = m} {m′ = m′} (inj₁ indices-differ)
