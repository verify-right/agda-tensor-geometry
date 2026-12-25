{-# OPTIONS --safe --without-K #-}
-- Example for Arithmetic.CroftonSectors: two sites p = (0,0), q = (3,4).
--
-- The only pair difference is p − q = (−3,−4), with perpendicular ray
-- (−4,3) in the upper half plane. With the axes, the circle is cut into six
-- sectors; on the sector between (0,1) and (−4,3) the sites are ordered by
-- ⟨(−4,4), ·⟩, which puts p before q (keys 0 < 4).
module Arithmetic.CroftonSectorsExample where

open import Arithmetic.CroftonSectors
open import Arithmetic.ProjectionChain using (Vec)
open import Data.List.Base using (List; []; _∷_)
open import Data.Product.Base using (_,_)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _/_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

open import Data.Integer.Base using (ℤ; +_; -[1+_])

private
  w : ℤ → ℤ → Vec
  w a b = (a / 1) , (b / 1)

sites : List Vec
sites = w (+ 0) (+ 0) ∷ w (+ 3) (+ 4) ∷ []

rays-two : rays sites ≡
  w (+ 1) (+ 0) ∷ w (+ 0) (+ 1) ∷ w (-[1+ 3 ]) (+ 3) ∷
  w -[1+ 0 ] (+ 0) ∷ w (+ 0) -[1+ 0 ] ∷ w (+ 4) -[1+ 2 ] ∷ []
rays-two = refl

sectors-two : sectors sites ≡
  (w (+ 1) (+ 0) , w (+ 0) (+ 1)) ∷ (w (+ 0) (+ 1) , w (-[1+ 3 ]) (+ 3)) ∷
  (w (-[1+ 3 ]) (+ 3) , w -[1+ 0 ] (+ 0)) ∷ (w -[1+ 0 ] (+ 0) , w (+ 0) -[1+ 0 ]) ∷
  (w (+ 0) -[1+ 0 ] , w (+ 4) -[1+ 2 ]) ∷ (w (+ 4) -[1+ 2 ] , w (+ 1) (+ 0)) ∷ []
sectors-two = refl

order-sector₂ : orderOn (interior (w (+ 0) (+ 1) , w (-[1+ 3 ]) (+ 3))) sites ≡ sites
order-sector₂ = refl

-- Opposite sector: the order reverses.
order-sector₅ : orderOn (interior (w (+ 0) -[1+ 0 ] , w (+ 4) -[1+ 2 ])) sites
  ≡ w (+ 3) (+ 4) ∷ w (+ 0) (+ 0) ∷ []
order-sector₅ = refl
