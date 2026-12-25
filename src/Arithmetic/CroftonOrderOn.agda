{-# OPTIONS --safe --without-K #-}
-- The site order `orderOn m` of a sector is a sorted permutation of the sites.
--
-- For a key k : Vec → ℚ, `insertBy k` inserts into a list sorted by k:
--
--   insertBy-↭      insertBy k x ys ↭ x ∷ ys
--   insertBy-sorted AllPairs (k a ≤ k b) ys → AllPairs (k a ≤ k b) (insertBy k x ys)
--
-- Hence, for the key ⟨m,·⟩,
--
--   orderOn-↭       orderOn m sites ↭ sites
--   orderOn-sorted  AllPairs (⟨m,a⟩ ≤ ⟨m,b⟩) (orderOn m sites)
--
-- The Boolean test of `insertBy` is split through `Dec` in separate helpers.
module Arithmetic.CroftonOrderOn where

open import Arithmetic.CroftonSectors using (insertBy; orderOn)
open import Arithmetic.ProjectionChain using (Vec; dot)
open import Data.Bool.Base using (if_then_else_)
open import Data.List.Base using (List; []; _∷_)
open import Data.List.Relation.Binary.Permutation.Propositional using (_↭_; refl; prep; swap; ↭-trans; ↭-sym)
open import Data.List.Relation.Binary.Permutation.Propositional.Properties using (All-resp-↭)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
import Data.List.Relation.Unary.All as All
open import Data.List.Relation.Unary.AllPairs using (AllPairs; []; _∷_)
open import Data.Rational.Base using (ℚ; _≤_)
import Data.Rational.Properties as Q
open import Relation.Nullary.Decidable using (Dec; yes; no; ⌊_⌋)

private
  ins-↭ : ∀ k x y ys (d : Dec (k x ≤ k y)) → insertBy k x ys ↭ x ∷ ys →
    (if ⌊ d ⌋ then x ∷ y ∷ ys else y ∷ insertBy k x ys) ↭ x ∷ y ∷ ys
  ins-↭ k x y ys (yes _) ih = refl
  ins-↭ k x y ys (no _)  ih = ↭-trans (prep y ih) (swap y x refl)

insertBy-↭ : ∀ k x ys → insertBy k x ys ↭ x ∷ ys
insertBy-↭ k x []       = refl
insertBy-↭ k x (y ∷ ys) = ins-↭ k x y ys (k x Q.≤? k y) (insertBy-↭ k x ys)

private
  ins-sorted : ∀ k x y ys (d : Dec (k x ≤ k y)) → All (λ z → k y ≤ k z) ys → AllPairs (λ a b → k a ≤ k b) ys →
    AllPairs (λ a b → k a ≤ k b) (insertBy k x ys) →
    AllPairs (λ a b → k a ≤ k b) (if ⌊ d ⌋ then x ∷ y ∷ ys else y ∷ insertBy k x ys)
  ins-sorted k x y ys (yes h) ay sy ih =
    (h ∷ All.map (λ {z} g → Q.≤-trans h g) ay) ∷ (ay ∷ sy)
  ins-sorted k x y ys (no n) ay sy ih =
    All-resp-↭ (↭-sym (insertBy-↭ k x ys)) (Q.<⇒≤ (Q.≰⇒> n) ∷ ay) ∷ ih

insertBy-sorted : ∀ k x ys → AllPairs (λ a b → k a ≤ k b) ys → AllPairs (λ a b → k a ≤ k b) (insertBy k x ys)
insertBy-sorted k x []       []         = [] ∷ []
insertBy-sorted k x (y ∷ ys) (ay ∷ sy) = ins-sorted k x y ys (k x Q.≤? k y) ay sy (insertBy-sorted k x ys sy)

orderOn-↭ : ∀ m sites → orderOn m sites ↭ sites
orderOn-↭ m []       = refl
orderOn-↭ m (p ∷ ps) = ↭-trans (insertBy-↭ (dot m) p (orderOn m ps)) (prep p (orderOn-↭ m ps))

orderOn-sorted : ∀ m sites → AllPairs (λ a b → dot m a ≤ dot m b) (orderOn m sites)
orderOn-sorted m []       = []
orderOn-sorted m (p ∷ ps) = insertBy-sorted (dot m) p (orderOn m ps) (orderOn-sorted m ps)
