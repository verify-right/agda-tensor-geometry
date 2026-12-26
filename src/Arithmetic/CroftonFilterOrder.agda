{-# OPTIONS --safe --without-K #-}
-- A projection that separates the sites determines a unique increasing
-- list for each subset. Filtering therefore preserves the projection order.
module Arithmetic.CroftonFilterOrder where

open import Arithmetic.CroftonDedupOrder using
  (Inj; Strict; strict-unique; adjDedup; adjDedup-strict; _≟v_)
open import Arithmetic.CroftonOrderOn using (orderOn-↭; orderOn-sorted)
open import Arithmetic.CroftonSectors using (orderOn)
open import Arithmetic.ProjectionChain using (Vec)
open import Arithmetic.CroftonSpectatorSplit {Vec} using (Unique; unique-↭)
open import Data.Bool.Base using (Bool; true)
open import Data.Bool.Properties using (T-≡)
open import Data.Empty using (⊥-elim)
open import Data.List.Base using (List; []; _∷_; filterᵇ)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-filter⁺; ∈-filter⁻)
open import Data.List.Relation.Binary.Permutation.Propositional using (↭-sym)
open import Data.List.Relation.Binary.Permutation.Propositional.Properties using (∈-resp-↭)
open import Data.List.Relation.Unary.All using (_∷_)
open import Data.List.Relation.Unary.AllPairs using (_∷_)
open import Data.List.Relation.Unary.AllPairs.Properties using (filter⁺)
open import Data.Product.Base using (_×_; proj₁; proj₂)
open import Function.Bundles using (Equivalence)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; subst)
open import Relation.Nullary.Decidable.Core using (T?; yes; no)

private
  adj-id : ∀ {xs : List Vec} → Unique xs → adjDedup xs ≡ xs
  adj-id {[]} _ = refl
  adj-id {x ∷ []} _ = refl
  adj-id {x ∷ y ∷ ys} ((x≢y ∷ _) ∷ u) with x ≟v y
  ... | yes eq = ⊥-elim (x≢y eq)
  ... | no _ = cong (x ∷_) (adj-id u)

orderOn-strict : ∀ m xs → Unique xs → Inj m xs → Strict m (orderOn m xs)
orderOn-strict m xs u inj =
  subst (Strict m) (adj-id (unique-↭ (↭-sym perm) u))
    (adjDedup-strict m (orderOn m xs) (orderOn-sorted m xs)
      (λ a b → inj (∈-resp-↭ perm a) (∈-resp-↭ perm b)))
  where perm = orderOn-↭ m xs

filter-order : ∀ (keep : Vec → Bool) m xs ys → Inj m ys → Unique xs → Unique ys →
  (∀ x → (x ∈ xs → x ∈ ys × keep x ≡ true) × (x ∈ ys → keep x ≡ true → x ∈ xs)) →
  filterᵇ keep (orderOn m ys) ≡ orderOn m xs
filter-order keep m xs ys inj ux uy mem =
  strict-unique m (filter⁺ test (orderOn-strict m ys uy inj)) (orderOn-strict m xs ux injX) fwd bwd
  where
  test = λ x → T? (keep x)
  px = orderOn-↭ m xs
  py = orderOn-↭ m ys

  injX : Inj m xs
  injX {x} {y} a b = inj (proj₁ (proj₁ (mem x) a)) (proj₁ (proj₁ (mem y) b))

  fwd : ∀ x → x ∈ filterᵇ keep (orderOn m ys) → x ∈ orderOn m xs
  fwd x h = ∈-resp-↭ (↭-sym px) (proj₂ (mem x) (∈-resp-↭ py (proj₁ pair))
    (Equivalence.to (T-≡ {keep x}) (proj₂ pair)))
    where pair = ∈-filter⁻ test {xs = orderOn m ys} h

  bwd : ∀ x → x ∈ orderOn m xs → x ∈ filterᵇ keep (orderOn m ys)
  bwd x h = ∈-filter⁺ test (∈-resp-↭ (↭-sym py) (proj₁ pair))
    (Equivalence.from (T-≡ {keep x}) (proj₂ pair))
    where pair = proj₁ (mem x) (∈-resp-↭ px h)
