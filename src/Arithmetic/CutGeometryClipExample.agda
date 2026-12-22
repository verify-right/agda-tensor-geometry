{-# OPTIONS --safe --without-K #-}
-- Example for Arithmetic.CutGeometryClip on the triangle of
-- Arithmetic.CutGeometryDualExample: the crossing of [C, A] with y = 1 is a
-- generator of the upper piece, hence lies in Upper f (Hull V).
module Arithmetic.CutGeometryClipExample where

open import Arithmetic.CutGeometry
open import Arithmetic.CutGeometryClip
open import Arithmetic.CutGeometryDualExample using (f; V′; A; C; <!)
open import Arithmetic.CutIntersection using (module Cut)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Product.Base using (_,_)
open import Data.Sum.Base using (inj₂)
open import Relation.Binary.PropositionalEquality using (refl)

open import Arithmetic.ProjectionBlend using (AffineForm)
open import Data.Rational.Base using (0ℚ; _<_)

p : 0ℚ < AffineForm.eval f C
p = <!

q : AffineForm.eval f A < 0ℚ
q = <!

crossing-in-upper : Upper f (Hull (_∈ V′)) (Cut.cut f {C} {A} p q)
crossing-in-upper = gen⁺-upper f V′
  (gen (inj₂ (C , A , there (there (here refl)) , here refl , p , q , refl)))
