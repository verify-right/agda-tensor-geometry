{-# OPTIONS --safe --without-K #-}

-- Certificate search for list permutations over a decidable setoid.
--
-- `search xs ys` removes the elements of xs one at a time from ys, each time by a decidable
-- membership test, and returns a proof of `xs ↭ ys` (the setoid permutation relation of the
-- standard library) when every removal succeeds.  It is a checker for concrete small lists:
-- `from-just (search S _≈?_ xs ys)` type-checks exactly when the search succeeds, and then the
-- result is a proof of `xs ↭ ys`.  The result is `nothing` only if some removal fails; it is
-- not claimed to be complete in general, and soundness is the proof term itself.
-- Reference: standard-library `Data.List.Relation.Binary.Permutation.Setoid`.

module Arithmetic.ListPermutationSearch where

open import Data.List.Base using (List; []; _∷_)
open import Data.List.Relation.Unary.Any using (Any; here; there; any?)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Product.Base using (∃; _,_; proj₁; proj₂)
open import Relation.Binary.Bundles using (Setoid)
open import Relation.Binary.Definitions using (Decidable)
open import Relation.Nullary.Decidable using (Dec; yes; no)
import Data.List.Relation.Binary.Pointwise as PW
import Data.List.Relation.Binary.Permutation.Setoid as Perm

module _ {c ℓ} (S : Setoid c ℓ) (_≈?_ : Decidable (Setoid._≈_ S)) where
  private module S = Setoid S
  open Perm S using (_↭_; refl; prep; swap; trans)

  -- remove a member of ys equivalent to x
  pick : ∀ x ys → Any (x S.≈_) ys → ∃ λ ys′ → x ∷ ys′ ↭ ys
  pick x (y ∷ ys) (here x≈y) = ys , prep x≈y (refl (PW.refl S.refl))
  pick x (y ∷ ys) (there x∈) =
    y ∷ proj₁ (pick x ys x∈) ,
    trans (swap S.refl S.refl (refl (PW.refl S.refl))) (prep S.refl (proj₂ (pick x ys x∈)))

  mutual
    search : (xs ys : List S.Carrier) → Maybe (xs ↭ ys)
    search []       []       = just (refl PW.[])
    search []       (_ ∷ _)  = nothing
    search (x ∷ xs) ys       = go x xs ys (any? (x ≈?_) ys)

    go : ∀ x xs ys → Dec (Any (x S.≈_) ys) → Maybe (x ∷ xs ↭ ys)
    go x xs ys (no _) = nothing
    go x xs ys (yes a) = step x a (search xs (proj₁ (pick x ys a)))

    step : ∀ x {xs ys} (a : Any (x S.≈_) ys) → Maybe (xs ↭ proj₁ (pick x ys a)) → Maybe (x ∷ xs ↭ ys)
    step x a nothing  = nothing
    step x a (just p) = just (trans (prep S.refl p) (proj₂ (pick x _ a)))
