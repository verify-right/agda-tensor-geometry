{-# OPTIONS --safe --without-K #-}
-- The universe of a list: its deduplicated points, enumerated as a vector with distinct entries.
--
-- For any list W, `pts : Vec Point size` lists the points of W once each (`deduplicate`),
-- `pts-inj` says its entries are distinct and `covers` that every point of W is an entry.
-- Same construction as Arithmetic.PointCutFlatten.Universe, which is specific to the sites of a tree.
module Arithmetic.ListUniverse where

open import Arithmetic.ConvexSplit using (Point)
open import Arithmetic.PointCutFlatten using (Covers)
open import Arithmetic.PointUniverse using (_≟P_)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.List.Base using (List; []; _∷_; length; deduplicate)
  renaming (lookup to lookupˡ)
open import Data.List.Membership.Propositional using () renaming (_∈_ to _∈ˡ_)
open import Data.List.Membership.Propositional.Properties using (∈-deduplicate⁺)
open import Data.List.Relation.Unary.All using (All; _∷_; [])
open import Data.List.Relation.Unary.AllPairs.Core using (_∷_; [])
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.List.Relation.Unary.Unique.Propositional using (Unique)
open import Data.List.Relation.Unary.Unique.DecPropositional.Properties using (deduplicate-!)
open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (_,_; ∃)
open import Data.Vec.Base using (Vec; lookup; tabulate)
import Data.Vec.Properties as V
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; trans; sym)

private
  inj-list : ∀ (U : List Point) → Unique U → ∀ (i j : Fin (length U)) → lookupˡ U i ≡ lookupˡ U j → i ≡ j
  inj-list (x ∷ U) (px ∷ pU) zero zero e = refl
  inj-list (x ∷ U) (px ∷ pU) zero (suc j) e = ⊥-elim (all-ne px j e)
    where
    all-ne : ∀ {x} {U : List Point} → All (λ y → x ≡ y → ⊥) U → ∀ j → x ≡ lookupˡ U j → ⊥
    all-ne (p ∷ _) zero = p
    all-ne (_ ∷ ps) (suc j) = all-ne ps j
  inj-list (x ∷ U) (px ∷ pU) (suc i) zero e = ⊥-elim (all-ne px i (sym e))
    where
    all-ne : ∀ {x} {U : List Point} → All (λ y → x ≡ y → ⊥) U → ∀ j → x ≡ lookupˡ U j → ⊥
    all-ne (p ∷ _) zero = p
    all-ne (_ ∷ ps) (suc j) = all-ne ps j
  inj-list (x ∷ U) (px ∷ pU) (suc i) (suc j) e = cong suc (inj-list U pU i j e)

  index-of : ∀ {U : List Point} {x} → x ∈ˡ U → ∃ λ (i : Fin (length U)) → lookupˡ U i ≡ x
  index-of (here refl) = zero , refl
  index-of (there m) with index-of m
  ... | i , e = suc i , e

module _ (W : List Point) where
  U : List Point
  U = deduplicate _≟P_ W

  size : ℕ
  size = length U

  pts : Vec Point size
  pts = tabulate (lookupˡ U)

  pts-inj : ∀ i j → lookup pts i ≡ lookup pts j → i ≡ j
  pts-inj i j e = inj-list U (deduplicate-! _≟P_ W) i j
    (trans (sym (V.lookup∘tabulate (lookupˡ U) i)) (trans e (V.lookup∘tabulate (lookupˡ U) j)))

  covers : Covers pts W
  covers m with index-of (∈-deduplicate⁺ _≟P_ m)
  ... | i , e = i , trans (V.lookup∘tabulate (lookupˡ U) i) e
