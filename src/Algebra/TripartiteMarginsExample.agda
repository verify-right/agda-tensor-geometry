{-# OPTIONS --safe --without-K #-}
-- The parity table on the 2×2×2 cube: T(x,y,z) = (−1)^{x+y+z}.
-- It has zero margins, hence is a 2-cycle of the tripartite complex.
module Algebra.TripartiteMarginsExample where

open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Integer.Base using (ℤ; +_; -_)
open import Data.Product.Base using (_×_; _,_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Algebra.TripartiteMargins 2 2 2

parity : Table
parity zero zero zero = + 1
parity zero zero (suc zero) = - + 1
parity zero (suc zero) zero = - + 1
parity zero (suc zero) (suc zero) = + 1
parity (suc zero) zero zero = - + 1
parity (suc zero) zero (suc zero) = + 1
parity (suc zero) (suc zero) zero = + 1
parity (suc zero) (suc zero) (suc zero) = - + 1

parity-margins : (∀ y z → M₁ parity y z ≡ + 0) × (∀ x z → M₂ parity x z ≡ + 0) × (∀ x y → M₃ parity x y ≡ + 0)
parity-margins =
  (λ { zero zero → refl; zero (suc zero) → refl; (suc zero) zero → refl; (suc zero) (suc zero) → refl })
  , (λ { zero zero → refl; zero (suc zero) → refl; (suc zero) zero → refl; (suc zero) (suc zero) → refl })
  , (λ { zero zero → refl; zero (suc zero) → refl; (suc zero) zero → refl; (suc zero) (suc zero) → refl })

parity-cycle : ∀ e → ∂₂ parity e ≡ + 0
parity-cycle = margins⇒cycle parity parity-margins
