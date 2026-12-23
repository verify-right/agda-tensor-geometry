{-# OPTIONS --safe --without-K #-}
-- Anchor extension over ℤ for the 1×1×1 table Y = (5).
module Arithmetic.AnchorExtensionExample where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Fin.Base using (zero; suc)
open import Data.List.Base using ([]; _∷_)
open import Data.Integer.Base using (ℤ; +_; -_)
open import Data.Integer.Properties using (+-*-commutativeRing)
open import Data.Product.Base using (_,_)
open import Data.Unit.Base using (tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Arithmetic.AnchorExtension +-*-commutativeRing
open import Tensor.Finite (CommutativeRing.commutativeSemiring +-*-commutativeRing) using (Tensor; act)



Y : Tensor (1 ∷ 1 ∷ 1 ∷ [])
Y _ = + 5

-- EY has the anchor entries −5 (one anchor), +5 (no anchor), −5 (all anchors), …
EY-active : act Es Y (suc zero , suc zero , suc zero , tt) ≡ + 5
EY-active = refl

EY-anchor : act Es Y (zero , suc zero , suc zero , tt) ≡ - + 5
EY-anchor = refl

EY-corner : act Es Y (zero , zero , zero , tt) ≡ - + 5
EY-corner = refl
