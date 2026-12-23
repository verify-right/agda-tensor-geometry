{-# OPTIONS --safe --without-K #-}
module Arithmetic.LayerSystemExample where

open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Vec.Base using (_∷_; [])
open import Data.Bool.Base using (Bool; true; false; not)
open import Relation.Nullary.Decidable using (⌊_⌋)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Arithmetic.CubeWeighted using (Pred)
open import Arithmetic.LayerSystem

-- Two cones on {0,1}: K₀ = ⟨{0}⟩, K₁ = ⟨{1}⟩, no further terms.
K : Seq 2
K zero          (a ∷ b ∷ []) = not b
K (suc zero)    (a ∷ b ∷ []) = not a
K (suc (suc _)) _            = false

-- Convex, with distinct facets: a layer system of length 2.
_ : ⌊ layer? 2 K ⌋ ≡ true
_ = refl

-- Length 3 with K₂ = K₀ is not convex: ∅ is a common facet... of nothing, but
-- {0} ∈ K₀ ∩ K₂ yet {0} ∉ K₁.
L : Seq 2
L zero = K 0
L (suc zero) = K 1
L (suc (suc _)) = K 0

_ : ⌊ convex? 3 L ⌋ ≡ false
_ = refl
