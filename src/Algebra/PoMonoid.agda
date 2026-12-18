{-# OPTIONS --safe --without-K #-}
-- Partially ordered monoids: the weakest structure in which payoff-zero elements behave.
--
-- A payoff for Harder–Narasimhan and Jordan–Hölder arguments takes values in an ordered group such as ℤ,
-- ℤ² or a lexicographic group. What the arguments use is far less: a monoid whose addition is monotone
-- on both sides, with a transitive order that is antisymmetric. No inverses, no commutativity of the
-- addition, no totality of the order and no decidability are assumed. `both-zero` is the one consequence
-- the payoff-zero sublattice needs: two elements ≤ ε whose sum is ≥ ε are both ε.
module Algebra.PoMonoid where

open import Level using (Level; suc; _⊔_)
open import Data.Product.Base using (_×_; _,_)
open import Relation.Binary.PropositionalEquality as PE using (_≡_)

record PoMonoid (g ℓ : Level) : Set (suc (g ⊔ ℓ)) where
  infix 4 _≤_
  infixl 6 _+_
  field
    Carrier   : Set g
    _≤_       : Carrier → Carrier → Set ℓ
    _+_       : Carrier → Carrier → Carrier
    ε         : Carrier
    ≤-trans   : ∀ {x y z} → x ≤ y → y ≤ z → x ≤ z
    antisym   : ∀ {x y} → x ≤ y → y ≤ x → x ≡ y
    +-monoˡ   : ∀ {x y} z → x ≤ y → x + z ≤ y + z
    +-monoʳ   : ∀ {x y} z → x ≤ y → z + x ≤ z + y
    identityˡ : ∀ x → ε + x ≡ x
    identityʳ : ∀ x → x + ε ≡ x

  both-zero : ∀ {a b} → a ≤ ε → b ≤ ε → ε ≤ a + b → a ≡ ε × b ≡ ε
  both-zero {a} {b} a≤ b≤ s = antisym a≤ a≥ , antisym b≤ b≥
    where
    a≥ : ε ≤ a
    a≥ = ≤-trans s (PE.subst (a + b ≤_) (identityʳ a) (+-monoʳ a b≤))
    b≥ : ε ≤ b
    b≥ = ≤-trans s (PE.subst (a + b ≤_) (identityˡ b) (+-monoˡ b a≤))
