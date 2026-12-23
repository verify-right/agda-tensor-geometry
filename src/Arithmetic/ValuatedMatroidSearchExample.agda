{-# OPTIONS --safe --without-K #-}
-- Local search on U_{1,3} with weights (5, 2, 7), started from the singleton {0}.
-- The search ends at {1}, the lightest singleton.
module Arithmetic.ValuatedMatroidSearchExample where

open import Data.Nat.Base as ℕ using (z≤n; s≤s)
open import Data.Fin.Base using (Fin) renaming (zero to fz; suc to fs)
open import Data.Fin.Properties using (any?; all?)
open import Data.Bool.Base using (true; false)
import Data.Bool.Properties as BP
open import Data.Integer.Base as ℤ using (ℤ; +≤+)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Relation.Nullary using (Dec)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans; sym)
open import Arithmetic.ValuatedMatroidLocal
open import Arithmetic.ValuatedMatroidWeights
open import Arithmetic.ValuatedMatroidUniform
open import Arithmetic.ValuatedMatroidSearch
open import Arithmetic.ValuatedMatroidLocalExample using (weights; X)

singleton? : ∀ B → Dec (Singleton {3} B)
singleton? B = any? (λ a → all? (λ k → B k BP.≟ ind a k))

weight-nonneg : ∀ C → Singleton {3} C → ℤ._≤_ (ℤ.+ 0) (ℤ.+ 0 ℤ.* ℤ.+ 0 ℤ.+ wt 3 C weights)
weight-nonneg C (a , h) rewrite wt-ext 3 C (ind a) weights h = go a
  where
  go : ∀ a → ℤ._≤_ (ℤ.+ 0) (ℤ.+ 0 ℤ.* ℤ.+ 0 ℤ.+ wt 3 (ind a) weights)
  go fz = +≤+ z≤n
  go (fs fz) = +≤+ z≤n
  go (fs (fs fz)) = +≤+ z≤n

-- Executable run: from {0} the search reaches a basis containing 1.
run : Σ (Subset 3) (λ B′ → Singleton {3} B′ × (∀ C → Singleton {3} C → ℤ._≤_ (ℤ.+ 0 ℤ.* ℤ.+ 0 ℤ.+ wt 3 B′ weights) (ℤ.+ 0 ℤ.* ℤ.+ 0 ℤ.+ wt 3 C weights)))
run = optimum X singleton? (ℤ.+ 0) (λ B → weight-nonneg B) (ind fz) (fz , λ k → refl)

reaches-1 : proj₁ run (fs fz) ≡ true
reaches-1 = refl
