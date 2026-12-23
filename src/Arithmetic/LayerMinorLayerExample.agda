{-# OPTIONS --safe --without-K #-}
module Arithmetic.LayerMinorLayerExample where

open import Data.Vec.Base using (_∷_; [])
open import Data.Bool.Base using (true; false)
open import Relation.Nullary.Decidable using (⌊_⌋)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Arithmetic.CubeWeighted using (Pred)
open import Arithmetic.LayerSystem using (Seq; layer?)
open import Arithmetic.LayerMinor using (win; lkS)
open import Arithmetic.LayerMinorLayer
open import Data.Bool.Base using (not)
open import Data.Nat.Base using (zero; suc)

-- The two cones ⟨{0}⟩, ⟨{1}⟩ of Arithmetic.LayerSystemExample form a layer system;
-- so does the window of its first term.
K : Seq 2
K zero          (a ∷ b ∷ []) = not b
K (suc zero)    (a ∷ b ∷ []) = not a
K (suc (suc _)) _            = false

_ : ⌊ layer? 2 K ⌋ ≡ true
_ = refl

_ : ⌊ layer? 1 (win 1 K) ⌋ ≡ true
_ = refl
