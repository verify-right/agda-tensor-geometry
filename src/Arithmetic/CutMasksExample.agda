{-# OPTIONS --safe --without-K #-}
-- A three-site cut: one site of each sign, with one of them left out of
-- Z and recovered only through the mask C.
module Arithmetic.CutMasksExample where

open import Data.Vec.Base using (Vec; []; _∷_)
open import Data.Fin.Subset using (Subset; inside; outside; _∪_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Arithmetic.CutMasks

-- Site 0 is positive, site 1 is zero, site 2 is negative.
signs : Vec Sign 3
signs = ⊕ ∷ 0s ∷ ⊖ ∷ []

-- Z holds the two nonzero sites; the mask C supplies the zero site as a
-- newly cut point instead.
Z C : Subset 3
Z = inside ∷ outside ∷ inside ∷ []
C = outside ∷ inside ∷ outside ∷ []

-- Both widened closed sides, their meet and the widened zero part, all
-- computed outright.
_ : closedSide⁺ signs Z C ≡ inside ∷ inside ∷ outside ∷ []
_ = refl

_ : closedSide⁻ signs Z C ≡ outside ∷ inside ∷ inside ∷ []
_ = refl

_ : meet signs Z C ≡ outside ∷ inside ∷ outside ∷ []
_ = refl

_ : zeroPart signs Z C ≡ outside ∷ inside ∷ outside ∷ []
_ = refl

-- The two general identities instantiated on this example.
_ : closedSide⁺ signs Z C ∪ closedSide⁻ signs Z C ≡ Z ∪ C
_ = cut-union signs Z C

_ : meet signs Z C ≡ zeroPart signs Z C
_ = cut-meet signs Z C
