{-# OPTIONS --safe --without-K #-}
-- Vertices of a concatenated edge walk: x lies on c ++ d from p iff it lies
-- on c from p or on d from p + Σc. (The same lemmas as in
-- Arithmetic.PolygonRotate, without its zero-edge normalisation.)
module Arithmetic.WalkVertices where

open import Arithmetic.ConvexSplit using (add)
open import Arithmetic.PolygonPerimeter using (sumV; sumV-++)
open import Arithmetic.ProjectionChain using (Vec; vertices; Polygon; edges)
open import Data.List.Base using (List; []; _∷_; _++_)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _+_)
import Data.Rational.Properties as Q
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)

private
  _⊞_ : Vec → Vec → Vec
  p ⊞ e = proj₁ p + proj₁ e , proj₂ p + proj₂ e


  ⊞-assoc′ : ∀ p u v → (p ⊞ u) ⊞ v ≡ p ⊞ add u v
  ⊞-assoc′ (a , b) (c , d) (e , f) = cong₂ _,_ (Q.+-assoc a c e) (Q.+-assoc b d f)

  add-comm : ∀ v w → add v w ≡ add w v
  add-comm (a , b) (c , d) = cong₂ _,_ (Q.+-comm a c) (Q.+-comm b d)

  ⊞-zero : ∀ p → p ⊞ (0ℚ , 0ℚ) ≡ p
  ⊞-zero (a , b) = cong₂ _,_ (Q.+-identityʳ a) (Q.+-identityʳ b)

  ⊞-cancel : ∀ p u v → add u v ≡ (0ℚ , 0ℚ) → (p ⊞ u) ⊞ v ≡ p
  ⊞-cancel p u v h = trans (⊞-assoc′ p u v) (trans (cong (p ⊞_) h) (⊞-zero p))

vertices-split : ∀ p c d {x} → x ∈ vertices p (c ++ d) →
  x ∈ vertices p c ⊎ x ∈ vertices (p ⊞ sumV c) d
vertices-split p [] d {x} m = inj₂ (subst (λ q → x ∈ vertices q d) (sym (⊞-zero p)) m)
vertices-split p (e ∷ c) d (here eq) = inj₁ (here eq)
vertices-split p (e ∷ c) d (there m) with vertices-split (p ⊞ e) c d m
... | inj₁ m′ = inj₁ (there m′)
... | inj₂ m′ = inj₂ (subst (λ q → _ ∈ vertices q d) (⊞-assoc′ p e (sumV c)) m′)

vertices-join₁ : ∀ p c d {x} → x ∈ vertices p c → x ∈ vertices p (c ++ d)
vertices-join₁ p [] d {x} (here eq) = vertices-head p d eq
  where
  vertices-head : ∀ p es {x} → x ≡ p → x ∈ vertices p es
  vertices-head p [] eq = here eq
  vertices-head p (e ∷ es) eq = here eq
vertices-join₁ p (e ∷ c) d (here eq) = here eq
vertices-join₁ p (e ∷ c) d (there m) = there (vertices-join₁ (p ⊞ e) c d m)

vertices-join₂ : ∀ p c d {x} → x ∈ vertices (p ⊞ sumV c) d → x ∈ vertices p (c ++ d)
vertices-join₂ p [] d {x} m = subst (λ q → x ∈ vertices q d) (⊞-zero p) m
vertices-join₂ p (e ∷ c) d m = there (vertices-join₂ (p ⊞ e) c d
  (subst (λ q → _ ∈ vertices q d) (sym (⊞-assoc′ p e (sumV c))) m))

