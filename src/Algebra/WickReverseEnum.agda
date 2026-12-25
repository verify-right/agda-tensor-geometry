{-# OPTIONS --safe --without-K #-}
-- Enumeration of the matchings of two words, indexed by their unmatched parts.
--
-- `splits l r` lists every `Split l r u v` (`Algebra.WickReverse`) with the same
-- recursion as `Algebra.Wick.Deletion.matchings`; `matchings-splits` says that
-- `forget` maps one list onto the other. `skipC`, `pairA` add a column on the
-- right word, and `revP` interchanges the words (`revP-skipC`, `revP-pairA`).
--
-- Source: the Lean statements sum over the finite type `Matching l r` and
-- reindex by the equivalence `reverseEquiv` (`WickReversalEquiv.lean`). A list
-- carries no `Fintype` structure, so `Algebra.WickReverseSum` proves the
-- reindexing by induction on the two enumerations instead.
module Algebra.WickReverseEnum where

open import Algebra.Wick using (module Deletion)
open import Algebra.WickReverse using (module Reverse)
open import Data.List.Base using (List; []; _∷_; _++_; map; concat; concatMap; length)
open import Data.List.Properties using (map-++; map-∘; map-cong; map-concatMap; concatMap-cong)
open import Data.Product.Base using (Σ; _,_)
open import Relation.Binary.PropositionalEquality as P using (_≡_; _≢_)

module Enumeration {a} {α : Set a} where

  open Deletion {a} {α}
  open Reverse {a} {α}

  -- A matching with its two residual parts.
  SplitP : List α → List α → Set a
  SplitP l r = Σ (List α) (λ u → Σ (List α) (λ v → Split l r u v))

  skipS : ∀ x {l r} → SplitP l r → SplitP (x ∷ l) r
  skipS x (u , v , S) = x ∷ u , v , skip S

  pairS : ∀ x {l r} (p : Pick r) → SplitP l (Pick.rest p) → SplitP (x ∷ l) r
  pairS x p (u , v , S) = u , v , pair (Pick.del p) S

  splits : (l r : List α) → List (SplitP l r)
  splits []      r = ([] , r , nil) ∷ []
  splits (x ∷ l) r = map (skipS x) (splits l r)
                     ++ concatMap (λ p → map (pairS x p) (splits l (Pick.rest p))) (dels r)

  toPacked : ∀ {l r} → SplitP l r → Packed l r
  toPacked (u , v , S) = u ++ v , forget S

  revP : ∀ {l r} → SplitP l r → SplitP r l
  revP (u , v , S) = v , u , reverse S

  ----------------------------------------------------------------------
  -- `splits` is the enumeration `matchings` of `Algebra.Wick`

  matchings-splits : ∀ l r → map toPacked (splits l r) ≡ matchings l r
  matchings-splits []      r = P.refl
  matchings-splits (x ∷ l) r =
    P.trans (map-++ toPacked (map (skipS x) (splits l r)) _)
      (P.cong₂ _++_ part₁ part₂)
    where
      part₁ : map toPacked (map (skipS x) (splits l r)) ≡ map (skipP x) (matchings l r)
      part₁ = P.trans (P.sym (map-∘ (splits l r)))
                (P.trans (map-cong (λ e → P.refl) (splits l r))
                  (P.trans (map-∘ (splits l r)) (P.cong (map (skipP x)) (matchings-splits l r))))
      part₂ : map toPacked (concatMap (λ p → map (pairS x p) (splits l (Pick.rest p))) (dels r))
              ≡ concatMap (λ p → map (pairP x p) (matchings l (Pick.rest p))) (dels r)
      part₂ = P.trans (map-concatMap toPacked _ (dels r))
                (concatMap-cong (λ p → P.trans (P.sym (map-∘ (splits l (Pick.rest p))))
                   (P.trans (map-cong (λ e → P.refl) (splits l (Pick.rest p)))
                     (P.trans (map-∘ (splits l (Pick.rest p)))
                        (P.cong (map (pairP x p)) (matchings-splits l (Pick.rest p)))))) (dels r))

  ----------------------------------------------------------------------
  -- Adding a column on the right

  skipC : ∀ x {l r} → SplitP r l → SplitP r (x ∷ l)
  skipC x (u , v , S) = u , x ∷ v , skipCol x S

  pairA : ∀ x {l r} (p : Pick r) → SplitP (Pick.rest p) l → SplitP r (x ∷ l)
  pairA x p (u , v , S) = u , v , pairAt x (Pick.del p) S

  revP-skipC : ∀ x {l r} (e : SplitP r l) → revP (skipC x e) ≡ skipS x (revP e)
  revP-skipC x (u , v , S) = P.cong (λ T → x ∷ v , u , T) (reverse-skipCol x S)

  revP-pairA : ∀ x {l r} (p : Pick r) (e : SplitP (Pick.rest p) l) →
               revP (pairA x p e) ≡ pairS x p (revP e)
  revP-pairA x p (u , v , S) = P.cong (λ T → v , u , T) (reverse-pairAt x (Pick.del p) S)

  splits-nil : ∀ r → splits r [] ≡ (r , [] , noCols r) ∷ []
  splits-nil []      = P.refl
  splits-nil (z ∷ r) = P.cong (λ L → map (skipS z) L ++ []) (splits-nil r)
