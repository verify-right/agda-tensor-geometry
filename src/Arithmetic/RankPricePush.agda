{-# OPTIONS --safe --without-K #-}
-- The push laws of the rank price at the vertex placement.
--
--   end4    price last5 (splice T) ≤ price y4 T      (a leg of dimension 1 adjoined at the centre O, at the end)
--   front4  price y4 T ≤ price first5 (extend T)     (adjoined in front)
--
-- The centre O is not one of the four sites a, a′, b, b′, so the new leg is a column leg of every flattening
-- and `Arithmetic.TensorFlatteningSplice.rank-splice` shows that no rank changes.  Eto, *The Integers We Thought We
-- Knew*, v1, Definition 3.2 (law (push)), https://hexagonmath.org/pdf/2612.04265v1#page=9 .
module Arithmetic.RankPricePush where

open import Data.Nat.Base using (ℕ; _≤_)
open import Data.Nat.Properties using (≤-reflexive)
open import Data.List.Base using (List; []; _∷_; length)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Product.Base using (_,_)
open import Relation.Nullary using (¬_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym)
open import Arithmetic.TensorFlattening using (QS; rk)
open import Arithmetic.TensorFlatteningSplice using (rank-splice; ins-sel)
open import Arithmetic.SquareStarOrder QS using (Site)
open Site
open import Arithmetic.SquareSitePlacement QS using (module Placement)
open import Arithmetic.SquarePriceTransport QS using (splice)
open import Arithmetic.StarRestriction QS using (extend)
open import Arithmetic.RankPricePlacement
open import Arithmetic.RankPrice
open import Tensor.Finite QS using (Tensor)

-- The sites of the four vertex legs.
yv : Fin 4 → Site
yv zero = a
yv (suc zero) = a′
yv (suc (suc zero)) = b
yv (suc (suc (suc zero))) = b′

open Placement yv O using (last5; first5)

end4 : ∀ {d₀ d₁ d₂ d₃} (T : Tensor (d₀ ∷ d₁ ∷ d₂ ∷ d₃ ∷ [])) →
  price last5 (splice (d₀ ∷ d₁ ∷ d₂ ∷ d₃ ∷ []) [] T) ≤ price yv T
end4 {d₀} {d₁} {d₂} {d₃} T = ≤-reflexive (P-cong
  (rank-splice ds [] (selS ds a yv) T) (rank-splice ds [] (selS ds a′ yv) T)
  (rank-splice ds [] (selS ds b yv) T) (rank-splice ds [] (selS ds b′ yv) T))
  where ds = d₀ ∷ d₁ ∷ d₂ ∷ d₃ ∷ []

front4 : ∀ {d₀ d₁ d₂ d₃} (T : Tensor (d₀ ∷ d₁ ∷ d₂ ∷ d₃ ∷ [])) →
  price yv T ≤ price first5 (extend T)
front4 {d₀} {d₁} {d₂} {d₃} T = ≤-reflexive (P-cong
  (sym (rank-splice [] ds (selS ds a yv) T)) (sym (rank-splice [] ds (selS ds a′ yv) T))
  (sym (rank-splice [] ds (selS ds b yv) T)) (sym (rank-splice [] ds (selS ds b′ yv) T)))
  where ds = d₀ ∷ d₁ ∷ d₂ ∷ d₃ ∷ []
