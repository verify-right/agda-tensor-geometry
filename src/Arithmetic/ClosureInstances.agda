{-# OPTIONS --safe --without-K #-}
-- Closure operators: convex combinations, hulls of point lists, reachability.
-- Segment certificates are the instance `Arithmetic.PathHull.Geometry.hull-closure`.
module Arithmetic.ClosureInstances where

open import Relation.ClosureOperator
open import Data.Product.Base using (∃; _×_; _,_)
open import Data.List.Membership.Propositional using (_∈_)
import Level
open import Function.Base using (id)
open import Relation.Binary.Construct.Closure.ReflexiveTransitive using (Star; ε; _◅◅_)
open import Arithmetic.ConvexCalculus using (module Calc)
open import Arithmetic.PlanarHull using (InHull; hull-point)
open import Arithmetic.EdgeCutGeometry using (hull-trans)

module Combinations M where
  open Calc M
  conv : ClosureOperator id Conv
  conv = record { return = gen ; bind = λ f h → conv-idem (conv-mono f h) }

hull : ClosureOperator (λ A p → p ∈ A) InHull
hull = record { return = hull-point ; bind = hull-trans }

module _ {a t} {A : Set a} (T : A → A → Set t) where
  Reach : (A → Set (a Level.⊔ t)) → A → Set _
  Reach W y = ∃ λ x → W x × Star T x y

  reach : ClosureOperator id Reach
  reach = record
    { return = λ w → _ , w , ε
    ; bind   = λ { f (_ , w , r) → let (_ , v , q) = f w in _ , v , q ◅◅ r } }
