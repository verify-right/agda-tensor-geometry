{-# OPTIONS --safe --without-K #-}
-- Vertices of a concatenated edge walk: x lies on c ++ d from p iff it lies
-- on c from p or on d from p + Σc. Arithmetic.PolygonRotate adds rotation and the
-- removal of zero edges.
module Arithmetic.WalkVertices where

open import Arithmetic.PointGroup using (add-assoc; add-identityʳ)
open import Arithmetic.ConvexSplit using (add)
open import Arithmetic.PolygonPerimeter using (sumV)
open import Arithmetic.ProjectionChain using (vertices)
open import Data.List.Base using (List; []; _∷_; _++_)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; sym; subst)

vertices-split : ∀ p c d {x} → x ∈ vertices p (c ++ d) →
  x ∈ vertices p c ⊎ x ∈ vertices (add p (sumV c)) d
vertices-split p [] d {x} m = inj₂ (subst (λ q → x ∈ vertices q d) (sym (add-identityʳ p)) m)
vertices-split p (e ∷ c) d (here eq) = inj₁ (here eq)
vertices-split p (e ∷ c) d (there m) with vertices-split (add p e) c d m
... | inj₁ m′ = inj₁ (there m′)
... | inj₂ m′ = inj₂ (subst (λ q → _ ∈ vertices q d) (add-assoc p e (sumV c)) m′)

vertices-join₁ : ∀ p c d {x} → x ∈ vertices p c → x ∈ vertices p (c ++ d)
vertices-join₁ p [] d {x} (here eq) = vertices-head p d eq
  where
  vertices-head : ∀ p es {x} → x ≡ p → x ∈ vertices p es
  vertices-head p [] eq = here eq
  vertices-head p (e ∷ es) eq = here eq
vertices-join₁ p (e ∷ c) d (here eq) = here eq
vertices-join₁ p (e ∷ c) d (there m) = there (vertices-join₁ (add p e) c d m)

vertices-join₂ : ∀ p c d {x} → x ∈ vertices (add p (sumV c)) d → x ∈ vertices p (c ++ d)
vertices-join₂ p [] d {x} m = subst (λ q → x ∈ vertices q d) (add-identityʳ p) m
vertices-join₂ p (e ∷ c) d m = there (vertices-join₂ (add p e) c d
  (subst (λ q → _ ∈ vertices q d) (sym (add-assoc p e (sumV c))) m))

