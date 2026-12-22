{-# OPTIONS --safe --without-K #-}
-- The tensor EPR on legs 0, 1 of shape (r, r, 1, 1, 1) is a spoke centre first and half of a
-- diagonal centre last.  With the star metric of the five sites (spokes O–v have length 1, two
-- vertices are at distance 2), the wire law prices it d · log r with d = 1 centre first and
-- d = 2 centre last, so one price per leg count cannot satisfy both
-- (`Arithmetic.SquarePlacedValue`).  The placements of the two readings differ on legs 0, 1 and
-- agree on the four vertex legs.
module Arithmetic.SquarePlacedValueExample where

open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Nat.Base using (ℕ)
open import Data.Rational.Properties using (+-*-commutativeRing)
open import Algebra.Bundles using (CommutativeRing)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Arithmetic.SquareStarOrder (CommutativeRing.commutativeSemiring +-*-commutativeRing)
  using (Site)
open Site
open import Arithmetic.SquareSitePlacement (CommutativeRing.commutativeSemiring +-*-commutativeRing)
  using (module Placement)
open import Data.List.Base using (_∷_; [])
open import Arithmetic.SquarePriceTransport (CommutativeRing.commutativeSemiring +-*-commutativeRing)
  using (skip)

y4 : Fin 4 → Site
y4 zero = a
y4 (suc zero) = a′
y4 (suc (suc zero)) = b
y4 (suc (suc (suc zero))) = b′

open Placement y4 O using (last5; first5; last5-skip)

-- The star metric on the five sites.
dist : Site → Site → ℕ
dist O O = 0
dist O _ = 1
dist _ O = 1
dist a a = 0
dist a′ a′ = 0
dist b b = 0
dist b′ b′ = 0
dist _ _ = 2

spoke : dist (first5 zero) (first5 (suc zero)) ≡ 1
spoke = refl

diagonal : dist (last5 zero) (last5 (suc zero)) ≡ 2
diagonal = refl

-- The vertex legs of the centre-first placement are y4.
vertices : ∀ k → first5 (suc k) ≡ y4 k
vertices k = refl

centre-last : last5 (suc (suc (suc (suc zero)))) ≡ O
centre-last = refl

-- The end instance of Adjoin places the four old legs at y4.
at-end : ∀ k → last5 (skip (2 ∷ 2 ∷ 2 ∷ 2 ∷ []) [] k) ≡ y4 k
at-end = last5-skip 2 2 2 2
