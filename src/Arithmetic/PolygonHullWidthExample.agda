{-# OPTIONS --safe --without-K #-}
-- The unit square and the unit square with its bottom edge split in two halves
-- have the same vertex hull, hence the same normal form, perimeter and width,
-- although their edge lists are not permutations of each other.
module Arithmetic.PolygonHullWidthExample where

open import Arithmetic.ConvexCalculus using (module Calc)
open import Arithmetic.ConvexClipTransport using (QModule)
open import Arithmetic.PolygonHullWidth
open import Arithmetic.PolygonNormalEdges using (normEdges)
open import Arithmetic.PolygonNormalEdgesExample using (squareSplit; half; 0<half)
open import Arithmetic.ProjectionChain using (Vec; vertices; edges)
open import Arithmetic.ProjectionChainExample using (square; zero; one)
open import Arithmetic.WalkTelescope using (QPlane)
open import Arithmetic.Zonogon using (∈L)
open import Data.List.Base using (List; []; _∷_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Product.Base using (_,_)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _+_)
import Data.Rational.Properties as Q
open import Relation.Binary.PropositionalEquality using (_≡_; refl; subst)

open QModule QPlane using (_⊕_; _⊙_)
open Calc QPlane using (Conv; gen; conv-mono; conv-idem; conv-mix)

o : Vec
o = zero , zero

Vsq Vsp : Vec → Set
Vsq = ∈L (vertices o (edges square))
Vsp = ∈L (vertices o (edges squareSplit))

private
  ½≤ : 0ℚ Data.Rational.Base.≤ half
  ½≤ = Q.<⇒≤ 0<half
  ½+½ : half + half ≡ 1ℚ
  ½+½ = refl

split⊆sq : ∀ {x} → Vsp x → Conv Vsq x
split⊆sq (here refl) = gen (here refl)
split⊆sq (there (here refl)) =
  subst (Conv Vsq) refl (conv-mix half half ½≤ ½≤ ½+½ (gen (here refl)) (gen (there (here refl))))
split⊆sq (there (there (here refl))) = gen (there (here refl))
split⊆sq (there (there (there (here refl)))) = gen (there (there (here refl)))
split⊆sq (there (there (there (there (here refl))))) = gen (there (there (there (here refl))))
split⊆sq (there (there (there (there (there (here refl)))))) = gen (here refl)

sq⊆split : ∀ {x} → Vsq x → Vsp x
sq⊆split (here refl) = here refl
sq⊆split (there (here refl)) = there (there (here refl))
sq⊆split (there (there (here refl))) = there (there (there (here refl)))
sq⊆split (there (there (there (here refl)))) = there (there (there (there (here refl))))
sq⊆split (there (there (there (there (here refl))))) = there (there (there (there (there (here refl)))))

hull-sq⊆split : HullIncl square o squareSplit o
hull-sq⊆split = conv-mono sq⊆split

hull-split⊆sq : HullIncl squareSplit o square o
hull-split⊆sq c = conv-idem (conv-mono split⊆sq c)

-- Equal vertex hulls give equal normal forms (also true by computation here).
same-normal-form : normEdges squareSplit ≡ normEdges square
same-normal-form = normEdges-hull {squareSplit} {o} {square} {o} hull-split⊆sq hull-sq⊆split
