{-# OPTIONS --safe --without-K #-}
-- Lemma A.10 in the carrier Rad: the hypotheses of `A10Hypotheses` for M := Rad.
--
-- Eto, The Integers We Thought We Knew, Lemma A.10:
-- https://hexagonmath.org/pdf/2612.04265v1#page=45
--
-- Arithmetic.A6toA10.Final.A10Hypotheses has the fields NI, hr, P, nc-case, col-case.
-- For M = Rad (Arithmetic.RadicalUnion):
--   NI, hr      `rad-noinf`, `rad-hasRoots` (Arithmetic.RadicalUnionRoots);
--   measK       derived: `measured-tower` (Arithmetic.A10Final);
--   AM, measM   derived: `measured-rad` (Arithmetic.A10Union);
-- so a non-collinear S contributes only the comparison of excesses `compare′`.
-- Remaining hypotheses of `a10-rad`:
--   P            a monotone price in Rad with the wire law (A6toA10.Assemble.Price);
--   nc-case      for non-collinear S and every ε: W_S + price S′ ≤ W_S′ + price S in Rad;
--   col-case     for collinear S: the data of A6toA10.Assemble.Col.ColData.
module Arithmetic.A10RadFinal where

open import Arithmetic.A10Final using (measured-tower)
open import Arithmetic.A10Finite using (RatHull; Measured; InSquare; far-set)
open import Arithmetic.A10Limit using (module Limit)
open import Arithmetic.A10Union using (measured-rad)
open import Arithmetic.A6toA10 using (module Assemble; module Final)
open import Arithmetic.FiniteLengthTower using (finite-tower)
open import Arithmetic.OrderedDomain using (OrderedDomain)
open import Arithmetic.PlanarEdgeSeparation using (NonCollinear)
open import Arithmetic.ProjectionChain using (Vec)
open import Arithmetic.RadicalUnion using (Rad; Rad-embedding)
open import Arithmetic.RadicalUnionRoots using (rad-hasRoots; rad-noinf)
open import Data.List.Base using (List; _∷_)
open import Data.Rational.Base as ℚ using (ℚ; 0ℚ) renaming (_<_ to _<ℚ_)
open import Relation.Nullary using (¬_)

module _ (cx cy ρ : ℚ) (0<ρ : 0ℚ <ℚ ρ) (x : Vec) (xs : List Vec) (inbox : InSquare cx cy ρ (x ∷ xs))
  (RS : NonCollinear (x ∷ xs) → RatHull (x ∷ xs))
  (RB : NonCollinear (x ∷ xs) → ∀ ε (0<ε : 0ℚ <ℚ ε) → RatHull (far-set cx cy ρ 0<ρ (x ∷ xs) ε 0<ε)) where

  private
    module F = Final Rad Rad-embedding cx cy ρ 0<ρ x xs inbox RS RB
    module A = Assemble Rad Rad-embedding cx cy ρ 0<ρ
    S = x ∷ xs

  module _ (P : A.Price)
    (cmp : (nc : NonCollinear S) → ∀ ε (0<ε : 0ℚ <ℚ ε) →
      OrderedDomain._≤_ Rad
        (OrderedDomain._+_ Rad (Measured.W (measured-rad (RS nc))) (A.Price.price P (far-set cx cy ρ 0<ρ S ε 0<ε)))
        (OrderedDomain._+_ Rad (Measured.W (measured-rad (RB nc ε 0<ε))) (A.Price.price P S)))
    (col-case : ¬ NonCollinear S → A.Col.ColData P S) where

    -- Every field of A10Hypotheses except `cmp` and `col-case` is discharged.
    H-rad : F.A10Hypotheses
    H-rad = record
      { NI = rad-noinf ; hr = rad-hasRoots ; P = P
      ; nc-case = λ nc → record
          { measK = Limit.tower-measured Rad Rad-embedding rad-noinf rad-hasRoots cx cy ρ 0<ρ S inbox (RS nc) (RB nc)
              (λ ε 0<ε → measured-tower cx cy ρ 0<ρ S inbox ε 0<ε (RS nc) (RB nc ε 0<ε) (finite-tower _))
          ; AM = measured-rad (RS nc)
          ; measM = λ ε 0<ε → measured-rad (RB nc ε 0<ε)
          ; compare′ = cmp nc }
      ; col-case = col-case }

    -- Lemma A.10 in Rad: W_S ≤ price S.
    a10-rad : OrderedDomain._≤_ Rad (F.width H-rad) (A.Price.price P S)
    a10-rad = F.a10 H-rad
