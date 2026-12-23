{-# OPTIONS --safe --without-K #-}
-- Arithmetic.ZonogonFree on the unit square: the difference of its first two
-- vertices lies in the zonogon of the square's edges.
module Arithmetic.ZonogonFreeExample where

open import Arithmetic.ConvexCalculus
open import Arithmetic.ConvexMinkowski
open import Arithmetic.ProjectionChain
open import Arithmetic.ProjectionChainExample
open import Arithmetic.WalkTelescope
open import Arithmetic.ZonogonFree
open import Arithmetic.ConvexClipTransport using (QModule)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Product.Base using (_,_)
open import Data.Rational.Base using (ℚ; 1ℚ; -_)
open import Relation.Binary.PropositionalEquality using (refl)

open Calc QPlane using (gen; Conv)
open QModule QPlane
open Mink QPlane using (Zono)

origin : Conv (λ q → q ∈ vertices (zero , zero) (edges square)) (zero , zero)
origin = gen (here refl)


diff-in-zonogon : Zono (edges square) ((zero , zero) ⊕ (- 1ℚ) ⊙ (one , zero))
diff-in-zonogon = zonogon-free (zero , zero) (edges square) (closed square) origin
  (gen (there (here refl)))
