{-# OPTIONS --safe --without-K #-}
-- Vertices of the walk of a cut on the low side of the line.
--
-- Theorem `low-vertex`. A vertex v of D ++ U with ⟨u,v⟩ < c is a vertex of the
-- cut-off run M = D₃ ++ U₁ from q + ed.
-- Theorem `mid-vertex`. Conversely every vertex of M is a vertex of D ++ U.
module Arithmetic.ClipCutVertices where

open import Arithmetic.ClipDecomp using (Cut)
open import Arithmetic.ClipExit using (Walk; nil; cons)
open import Arithmetic.ClipWalk
open import Arithmetic.ConvexSplit using (Point; add)
open import Arithmetic.PolygonRotate using (vertices-join₁)
open import Arithmetic.ProjectionChain using (Vec; dot; vertices)
open import Data.Empty using (⊥-elim)
open import Data.List.Base using (List; []; _∷_; _++_)
open import Data.List.Membership.Propositional using (_∈_)
import Data.List.Membership.Propositional.Properties as Mem
import Data.List.Relation.Unary.All as All
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Rational.Base using (_≤_; _<_)
import Data.Rational.Properties as Q
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; subst)

private
  join : ∀ {p A q B x} → Walk p A q → x ∈ vertices q B → x ∈ vertices p (A ++ B)
  join nil m = m
  join (cons w) m = there (join w m)

module _ {u c p₀ D U} (X : Cut u c p₀ D U) where
  open Cut X

  mid-vertex : ∀ {x} → x ∈ vertices (add q ed) (D₃ ++ U₁) → x ∈ vertices p₀ (D ++ U)
  mid-vertex m = subst (λ E → _ ∈ vertices p₀ E) (sym edges-eq)
    (join walk-pre (there (vertices-join₁ (add q ed) (D₃ ++ U₁) (ed′ ∷ U₃) m)))

  low-vertex : ∀ {x} → x ∈ vertices p₀ (D ++ U) → dot u x < c → x ∈ vertices (add q ed) (D₃ ++ U₁)
  low-vertex {x} m lt = go₁ (vertices-++ walk-pre (subst (λ E → x ∈ vertices p₀ E) edges-eq m))
    where
    go₃ : x ∈ vertices r (ed′ ∷ U₃) → x ∈ vertices (add q ed) (D₃ ++ U₁)
    go₃ (here eq) = subst (_∈ vertices (add q ed) (D₃ ++ U₁)) (sym eq) (walk-end∈ walk-mid)
    go₃ (there m′) = ⊥-elim (Q.≤⇒≯ (post-in m′) lt)
    go₂ : x ∈ vertices (add q ed) ((D₃ ++ U₁) ++ ed′ ∷ U₃) → x ∈ vertices (add q ed) (D₃ ++ U₁)
    go₂ m′ with vertices-++ walk-mid m′
    ... | inj₁ k = k
    ... | inj₂ k = go₃ k
    go₁ : x ∈ vertices p₀ D₁ ⊎ x ∈ vertices q (ed ∷ (D₃ ++ U₁) ++ ed′ ∷ U₃) → x ∈ vertices (add q ed) (D₃ ++ U₁)
    go₁ (inj₁ k) = ⊥-elim (Q.≤⇒≯ (All.lookup pre-in (Mem.∈-map⁺ (dot u) k)) lt)
    go₁ (inj₂ (here eq)) = ⊥-elim (Q.≤⇒≯ (subst (λ z → c ≤ dot u z) (sym eq) q-in) lt)
    go₁ (inj₂ (there k)) = go₂ k
