{-# OPTIONS --safe --without-K #-}

-- The difference of two lists of distinct elements.
--
-- Two lists p and p' without repetitions share a common part K; what remains of p is X and
-- what remains of p' is Y, and no element of Y occurs in p:
--
--   p ↭ K ++ X,   p' ↭ K ++ Y,   Y ∩ p = ∅.
--
-- This is the multiset (here: set) difference p \ p', p' \ p with their intersection.  It is
-- used for the first changed column of a Garnir exchange (Arithmetic.GarnirPositions).
-- The lengths of X and Y agree when p and p' have the same length.

open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
open import Relation.Binary.Definitions using (DecidableEquality)

module Arithmetic.MultisetDifference {A : Set} (_≟_ : DecidableEquality A) where

open import Data.List.Base using (List; []; _∷_; _++_)
open import Data.List.Membership.Propositional using (_∈_; _∉_)
open import Data.List.Membership.Propositional.Properties using (∈-++⁺ʳ; ∈-∃++)
open import Data.List.Membership.DecPropositional _≟_ using (_∈?_)
open import Data.List.Relation.Binary.Permutation.Propositional using (_↭_; prep; swap; refl; trans; ↭-sym)
open import Data.List.Relation.Binary.Permutation.Propositional.Properties using (shift; ∈-resp-↭; All-resp-↭)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
import Data.List.Relation.Unary.All as All
open import Data.List.Relation.Unary.AllPairs using (AllPairs; []; _∷_)
open import Data.List.Relation.Unary.Unique.Propositional using (Unique)
open import Data.Product.Base using (Σ; _×_; _,_)
open import Relation.Nullary.Decidable using (yes; no)
open import Relation.Binary.PropositionalEquality using (sym; subst)
open import Data.List.Relation.Unary.Any using (here; there)

------------------------------------------------------------------------
-- Uniqueness is invariant under permutation

Unique-↭ : ∀ {xs ys : List A} → xs ↭ ys → Unique xs → Unique ys
Unique-↭ refl u = u
Unique-↭ (prep x p) (a ∷ u) = All-resp-↭ p a ∷ Unique-↭ p u
Unique-↭ (swap x y p) ((x≢y ∷ x≢) ∷ y≢ ∷ u) =
  (((λ e → x≢y (sym e)) ∷ All-resp-↭ p y≢) ∷ All-resp-↭ p x≢ ∷ Unique-↭ p u)
Unique-↭ (trans p q) u = Unique-↭ q (Unique-↭ p u)

------------------------------------------------------------------------
-- Difference

Diff : List A → List A → Set
Diff p p' = Σ (List A) λ K → Σ (List A) λ X → Σ (List A) λ Y →
  (p ↭ K ++ X) × (p' ↭ K ++ Y) × All (_∉ p) Y

private
  step-in : ∀ a p0 p'' p' → p' ↭ a ∷ p'' → Unique p' → Diff p0 p'' → Diff (a ∷ p0) p'
  step-in a p0 p'' p' pp up' (K , X , Y , e1 , e2 , Yn) =
    a ∷ K , X , Y , prep a e1 , trans pp (prep a e2) , All.tabulate notin
    where
      a∉ : All (a ≢_) p''
      a∉ = head (Unique-↭ pp up')
        where
          head : ∀ {l : List A} → Unique (a ∷ l) → All (a ≢_) l
          head (h ∷ _) = h
      notin : ∀ {y} → y ∈ Y → y ∉ a ∷ p0
      notin {y} y∈Y (here y≡a) =
        All.lookup a∉ (∈-resp-↭ (↭-sym e2) (∈-++⁺ʳ K y∈Y)) (sym y≡a)
      notin y∈Y (there y∈p0) = All.lookup Yn y∈Y y∈p0

  step-out : ∀ a p0 p' → a ∉ p' → Diff p0 p' → Diff (a ∷ p0) p'
  step-out a p0 p' a∉ (K , X , Y , e1 , e2 , Yn) =
    K , a ∷ X , Y , trans (prep a e1) (↭-sym (shift a K X)) , e2 , All.tabulate notin
    where
      notin : ∀ {y} → y ∈ Y → y ∉ a ∷ p0
      notin {y} y∈Y (here y≡a) =
        a∉ (∈-resp-↭ (↭-sym e2) (subst (_∈ K ++ Y) y≡a (∈-++⁺ʳ K y∈Y)))
      notin y∈Y (there y∈p0) = All.lookup Yn y∈Y y∈p0

diff : ∀ p p' → Unique p → Unique p' → Diff p p'
diff [] p' _ _ = [] , [] , p' , refl , refl , All.universal (λ y ()) p'
diff (a ∷ p0) p' (_ ∷ u0) up' with a ∈? p'
... | no a∉ = step-out a p0 p' a∉ (diff p0 p' u0 up')
... | yes a∈ = step-in-at (∈-∃++ a∈)
  where
    tl : ∀ {l : List A} → Unique (a ∷ l) → Unique l
    tl (_ ∷ u) = u

    step-in-at : Σ (List A) (λ ys → Σ (List A) λ zs → p' ≡ ys ++ a ∷ zs) → Diff (a ∷ p0) p'
    step-in-at (ys , zs , eq) =
      step-in a p0 (ys ++ zs) p' pp up' (diff p0 (ys ++ zs) u0 (tl (Unique-↭ pp up')))
      where
        pp : p' ↭ a ∷ ys ++ zs
        pp = subst (_↭ a ∷ ys ++ zs) (sym eq) (shift a ys zs)
