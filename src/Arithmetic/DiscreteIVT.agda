{-# OPTIONS --safe --without-K #-}
-- Discrete intermediate value theorem: an integer sequence whose
-- consecutive terms differ by at most one takes every value between its
-- first and last term.  The index is found by scanning from the left.
module Arithmetic.DiscreteIVT where

open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Integer.Base using (ℤ; _≤_; _<_; pred) renaming (suc to sucℤ)
open import Data.Integer.Properties as Z
open import Data.Vec.Base using (Vec; []; _∷_; lookup; last)
open import Data.Product.Base using (_×_; _,_; ∃)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Unit.Base using (⊤; tt)
open import Relation.Nullary using (yes; no)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym)

-- |y − x| ≤ 1
Step : ℤ → ℤ → Set
Step x y = (y ≡ x) ⊎ (y ≡ sucℤ x) ⊎ (y ≡ pred x)

Steps : ∀ {n} → Vec ℤ n → Set
Steps []           = ⊤
Steps (x ∷ [])     = ⊤
Steps (x ∷ y ∷ ys) = Step x y × Steps (y ∷ ys)

Between : ℤ → ℤ → ℤ → Set
Between a b m = (a ≤ m × m ≤ b) ⊎ (b ≤ m × m ≤ a)

private
  up : ∀ {x y m} → Step x y → x < m → y ≤ m
  up (inj₁ refl)          x<m = Z.<⇒≤ x<m
  up (inj₂ (inj₁ refl))   x<m = Z.i<j⇒suc[i]≤j x<m
  up {x} (inj₂ (inj₂ refl)) x<m = Z.≤-trans (Z.i≤j⇒pred[i]≤j (Z.≤-refl {x})) (Z.<⇒≤ x<m)

  down : ∀ {x y m} → Step x y → m < x → m ≤ y
  down (inj₁ refl)        m<x = Z.<⇒≤ m<x
  down {x} (inj₂ (inj₁ refl)) m<x = Z.≤-trans (Z.<⇒≤ m<x) (Z.i≤suc[i] x)
  down (inj₂ (inj₂ refl)) m<x = Z.i<j⇒i≤pred[j] m<x

discrete-ivt : ∀ {k} (a : Vec ℤ (suc k)) → Steps a → ∀ m →
  Between (lookup a zero) (last a) m → ∃ λ i → lookup a i ≡ m
discrete-ivt (x ∷ [])         _ m (inj₁ (x≤m , m≤x)) = zero , Z.≤-antisym x≤m m≤x
discrete-ivt (x ∷ [])         _ m (inj₂ (x≤m , m≤x)) = zero , Z.≤-antisym x≤m m≤x
discrete-ivt (x ∷ y ∷ ys) (s , ss) m b with x Z.≟ m
... | yes eq = zero , eq
... | no ne with b
...   | inj₁ (x≤m , m≤l) with discrete-ivt (y ∷ ys) ss m (inj₁ (up s (Z.≤∧≢⇒< x≤m ne) , m≤l))
...     | i , e = suc i , e
discrete-ivt (x ∷ y ∷ ys) (s , ss) m b | no ne | inj₂ (l≤m , m≤x)
  with discrete-ivt (y ∷ ys) ss m (inj₂ (l≤m , down s (Z.≤∧≢⇒< m≤x (λ e → ne (sym e)))))
... | i , e = suc i , e
