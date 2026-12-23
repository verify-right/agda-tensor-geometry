{-# OPTIONS --safe --without-K #-}
-- Edge walks: concatenation, splitting, endpoints, and monotone projections.
--
-- `Walk p E q` (Arithmetic.ClipExit) says that the edges E lead from p to q.
-- This module proves the structural facts used to cut a closed walk into
-- a falling and a rising part:
--
--   walk-total    Walk p E (p + ΣE);
--   walk-unique   the endpoint is determined;
--   walk-++       concatenation; walk-split  its converse;
--   walk-end∈     the endpoint is a vertex;
--   vertices-++   a vertex of a concatenation lies on one of the parts;
--   fall-below, rise-above, rise-below
--                 along edges with ⟨u,e⟩ ≤ 0 (resp. ≥ 0) the projection ⟨u,·⟩
--                 never rises (falls), so it stays below c (above c, below
--                 the final value).
module Arithmetic.ClipWalk where

open import Arithmetic.ClipExit using (Walk; nil; cons; dot-add)
open import Arithmetic.ConvexSplit using (Point; add)
open import Arithmetic.PolygonPerimeter using (sumV)
open import Arithmetic.ProjectionChain using (Vec; dot; vertices)
open import Data.List.Base using (List; []; _∷_; _++_)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Product.Base using (_×_; _,_; ∃)
open import Data.Rational.Base using (ℚ; 0ℚ; _+_; _≤_; _<_)
import Data.Rational.Properties as Q
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)

private
  add-assoc : ∀ u v w → add (add u v) w ≡ add u (add v w)
  add-assoc (a , b) (c , d) (e , f) = cong₂ _,_ (Q.+-assoc a c e) (Q.+-assoc b d f)

  add-zero : ∀ p → add p (0ℚ , 0ℚ) ≡ p
  add-zero (a , b) = cong₂ _,_ (Q.+-identityʳ a) (Q.+-identityʳ b)

walk-total : ∀ p E → Walk p E (add p (sumV E))
walk-total p [] = subst (Walk p []) (sym (add-zero p)) nil
walk-total p (e ∷ es) =
  subst (Walk p (e ∷ es)) (add-assoc p e (sumV es)) (cons (walk-total (add p e) es))

walk-unique : ∀ {p E q q′} → Walk p E q → Walk p E q′ → q ≡ q′
walk-unique nil nil = refl
walk-unique (cons w) (cons w′) = walk-unique w w′

walk-++ : ∀ {p A q B r} → Walk p A q → Walk q B r → Walk p (A ++ B) r
walk-++ nil w = w
walk-++ (cons v) w = cons (walk-++ v w)

walk-split : ∀ {p} A {B r} → Walk p (A ++ B) r → ∃ λ q → Walk p A q × Walk q B r
walk-split [] w = _ , nil , w
walk-split (e ∷ A) (cons w) with walk-split A w
... | q , v , w′ = q , cons v , w′

walk-end∈ : ∀ {p E q} → Walk p E q → q ∈ vertices p E
walk-end∈ nil = here refl
walk-end∈ (cons w) = there (walk-end∈ w)

start∈ : ∀ p E → p ∈ vertices p E
start∈ p [] = here refl
start∈ p (e ∷ es) = here refl

-- A vertex of a concatenation of walks lies on one of them.
vertices-++ : ∀ {p A q B x} → Walk p A q → x ∈ vertices p (A ++ B) →
  x ∈ vertices p A ⊎ x ∈ vertices q B
vertices-++ nil m = inj₂ m
vertices-++ (cons w) (here eq) = inj₁ (here eq)
vertices-++ (cons w) (there m) with vertices-++ w m
... | inj₁ m′ = inj₁ (there m′)
... | inj₂ m′ = inj₂ m′

private
  step-≤ : ∀ u p e → dot u e ≤ 0ℚ → dot u (add p e) ≤ dot u p
  step-≤ u p e h = subst (_≤ dot u p) (sym (dot-add u p e))
    (subst (dot u p + dot u e ≤_) (Q.+-identityʳ (dot u p)) (Q.+-monoʳ-≤ (dot u p) h))

  step-≥ : ∀ u p e → 0ℚ ≤ dot u e → dot u p ≤ dot u (add p e)
  step-≥ u p e h = subst (dot u p ≤_) (sym (dot-add u p e))
    (subst (_≤ dot u p + dot u e) (Q.+-identityʳ (dot u p)) (Q.+-monoʳ-≤ (dot u p) h))

-- Along falling edges the projection stays below c once it starts below c.
fall-below : ∀ u c p E → All (λ e → dot u e ≤ 0ℚ) E → dot u p < c →
  ∀ {x} → x ∈ vertices p E → dot u x < c
fall-below u c p [] [] h (here refl) = h
fall-below u c p (e ∷ es) (le ∷ les) h (here refl) = h
fall-below u c p (e ∷ es) (le ∷ les) h (there m) =
  fall-below u c (add p e) es les (Q.≤-<-trans (step-≤ u p e le) h) m

-- Along rising edges the projection stays above c once it starts above c.
rise-above : ∀ u c p E → All (λ e → 0ℚ ≤ dot u e) E → c ≤ dot u p →
  ∀ {x} → x ∈ vertices p E → c ≤ dot u x
rise-above u c p [] [] h (here refl) = h
rise-above u c p (e ∷ es) (le ∷ les) h (here refl) = h
rise-above u c p (e ∷ es) (le ∷ les) h (there m) =
  rise-above u c (add p e) es les (Q.≤-trans h (step-≥ u p e le)) m

-- Along rising edges every vertex is below the endpoint.
rise-below : ∀ u {p E q} → All (λ e → 0ℚ ≤ dot u e) E → Walk p E q →
  ∀ {x} → x ∈ vertices p E → dot u x ≤ dot u q
rise-below u [] nil (here refl) = Q.≤-refl
rise-below u (le ∷ les) (cons w) (here refl) =
  Q.≤-trans (step-≥ u _ _ le) (rise-below u les w (start∈ _ _))
rise-below u (le ∷ les) (cons w) (there m) = rise-below u les w m
